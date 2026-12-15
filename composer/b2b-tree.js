// Drawing of the BethToBell trees (Beth and Bell) from the JSON written
// by bethtobell.pl (b2b_json/3).  Code: Claude (Anthropic), for Joseph
// Vidal-Rosset.  The idea of drawing the tree in HTML, with the source of
// each line highlighted, comes from Wolfgang Schwarz's Tree Proof
// Generator (umsu.de/trees); no code is taken from it.
//
//   B2BTree.render(tree, container, { numbers, tex, kripke })  -> redraw()
//   B2BTree.renderKripke(model, container, firstOrder)
// With tex: true (SWI-Tinker, Ctrl-M), formulas, names and rules are TeX,
// written between \( \) for MathJax; call the returned redraw() once
// MathJax has typeset the tree, since the edges depend on the layout.
//
// A tree node is { world, line, lines: [...], mark, children: [...] }:
//   world  name of the world (Bell) or null (Beth)
//   line   true if the node opens a new world (horizontal line)
//   lines  { n, f, q, chk, new, rule, from, trans }
//   mark   closed | open | chosen | limit | loop | loop_chosen | inner | fork
//   loop   (loop marks) the UI instances left out because they only repeat lines
// A fork with one prong is drawn without a vertical edge: the new world
// is written under the block, below its horizontal line.
var B2BTree = (function () {
  "use strict";

  var SUB = "₀₁₂₃₄₅₆₇₈₉";
  var MARK = { closed: "×", open: "○", chosen: "⊙", limit: "⋮",
               loop: "↺", loop_chosen: "↺ ⊙" };
  var TITLE = { closed: "closed branch", open: "open branch",
                chosen: "open branch used for the countermodel",
                limit: "resource limit reached",
                loop: "loop: UI on the new names would only repeat lines already written",
                loop_chosen: "loop: UI on the new names would only repeat lines already written; branch used for the countermodel" };

  function el(tag, cls, text) {
    var e = document.createElement(tag);
    if (cls) e.className = cls;
    if (text !== undefined && text !== null) e.textContent = text;
    return e;
  }

  function worldName(w) {
    // states of knowledge: sk0, sk1, ... (the prover may also send w0, w1, ...)
    return w.replace(/^(?:w|sk)(\d+)$/, function (m, d) {
      return "sk" + d.split("").map(function (c) { return SUB[+c]; }).join("");
    });
  }

  function lineEl(l, opts) {
    var d = el("div", "ln" + (l.trans ? " trans" : ""));
    if (l.n !== null) d.setAttribute("data-n", l.n);
    if (l.from !== null) d.setAttribute("data-from", l.from);
    if (opts.numbers && l.n !== null) d.appendChild(el("span", "num", l.n + "."));
    d.appendChild(el("span", "f", opts.tex ? "\\(" + l.f + "\\)" : l.f));
    if (l.chk) d.appendChild(el("span", "chk", "✓"));
    if (l["new"]) d.appendChild(el("span", "new", "(" + (opts.tex ? "\\(" + l["new"] + "\\)" : l["new"]) + " new)"));
    if (opts.numbers && l.rule) {
      d.appendChild(el("span", "just", "[" + l.rule + (l.from !== null ? " " + l.from : "") + "]"));
    }
    return d;
  }

  // the block of a node; the name of a new state of knowledge is written
  // below its horizontal line, inside the block, so that it cannot be read
  // as belonging to the state above (the first one has no line)
  function blockEl(node, opts) {
    var w = el("div", "bwrap");
    var b = el("div", "block" + (node.line ? " world" : ""));
    if (node.world) (node.line ? b : w).appendChild(el("div", "wname", worldName(node.world)));
    node.lines.forEach(function (l) { b.appendChild(lineEl(l, opts)); });
    if (node.loop && node.loop.length) {
      var sk = node.loop.slice(0, 4).join(", ") + (node.loop.length > 4 ? ", …" : "");
      b.appendChild(el("div", "loopnote", "loop: UI would only repeat " + sk));
    }
    if (MARK[node.mark]) {
      var m = el("div", "mark " + node.mark, MARK[node.mark]);
      m.title = TITLE[node.mark];
      b.appendChild(m);
    }
    w.appendChild(b);
    return w;
  }

  function nodeEl(node, opts) {
    var col = el("div", "node"), cur = node;
    col.appendChild(blockEl(cur, opts));
    while (cur.mark === "fork" && cur.children.length === 1) {
      cur = cur.children[0];
      col.appendChild(blockEl(cur, opts));
    }
    if (cur.children.length > 0) {
      var kids = el("div", "kids");
      cur.children.forEach(function (c) { kids.appendChild(nodeEl(c, opts)); });
      col.appendChild(kids);
    }
    return col;
  }

  // edges: from the last block of a node to the first block of each child
  function drawEdges(wrap, svg) {
    var box = wrap.getBoundingClientRect();
    svg.setAttribute("width", wrap.scrollWidth);
    svg.setAttribute("height", wrap.scrollHeight);
    while (svg.firstChild) svg.removeChild(svg.firstChild);
    wrap.querySelectorAll(".kids").forEach(function (kids) {
      var parent = kids.previousElementSibling.querySelector(".block");
      var p = parent.getBoundingClientRect();
      var x1 = p.left - box.left + p.width / 2, y1 = p.bottom - box.top + 2;
      Array.prototype.forEach.call(kids.children, function (child) {
        var c = child.firstElementChild.getBoundingClientRect();
        var x2 = c.left - box.left + c.width / 2, y2 = c.top - box.top - 2;
        var ln = document.createElementNS("http://www.w3.org/2000/svg", "line");
        ln.setAttribute("x1", x1); ln.setAttribute("y1", y1);
        ln.setAttribute("x2", x2); ln.setAttribute("y2", y2);
        svg.appendChild(ln);
      });
    });
  }

  // hovering a line highlights the line it comes from
  function hover(wrap) {
    wrap.querySelectorAll(".ln[data-from]").forEach(function (d) {
      var src = wrap.querySelector('.ln[data-n="' + d.getAttribute("data-from") + '"]');
      if (!src) return;
      d.addEventListener("mouseenter", function () { src.classList.add("src"); d.classList.add("cur"); });
      d.addEventListener("mouseleave", function () { src.classList.remove("src"); d.classList.remove("cur"); });
    });
  }

  function mount(content, container, onLayout) {
    container.innerHTML = "";
    var scroll = el("div", "b2b-scroll");
    var wrap = el("div", "b2b-tree");
    var svg = document.createElementNS("http://www.w3.org/2000/svg", "svg");
    svg.setAttribute("class", "edges");
    wrap.appendChild(svg);
    wrap.appendChild(content);
    scroll.appendChild(wrap);
    container.appendChild(scroll);
    var redraw = function () { drawEdges(wrap, svg); };
    requestAnimationFrame(redraw);
    if (document.fonts && document.fonts.ready) document.fonts.ready.then(redraw);
    if (onLayout) onLayout(wrap);
    return redraw;
  }

  function render(tree, container, opts) {
    opts = opts || {};
    var content = nodeEl(tree, opts);
    if (opts.kripke) content.classList.add("kripke");
    return mount(content, container, hover);
  }

  // a Kripke model, drawn as a tree of worlds
  function kripkeNode(m, fo) {
    var atoms = m.atoms.length ? m.atoms.join(", ") : "∅";
    var lines = [];
    if (fo) lines.push({ n: null, f: "D = {" + m.domain.join(", ") + "}", from: null });
    lines.push({ n: null, f: atoms, from: null });
    return { world: m.name, line: false, lines: lines, mark: "inner",
             children: m.children.map(function (c) { return kripkeNode(c, fo); }) };
  }

  function renderKripke(model, container, fo) {
    var t = kripkeNode(model, fo);
    var content = nodeEl(t, {});
    content.classList.add("kripke");
    return mount(content, container);
  }

  return { render: render, renderKripke: renderKripke, worldName: worldName };
})();
if (typeof module !== "undefined") module.exports = B2BTree;
