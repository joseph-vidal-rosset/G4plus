// SWI-Tinker: Ctrl-M (Cmd-M) draws the proofs of the last query, each one
// just below its LaTeX source, so that the summary printed after the proofs
// stays last; Ctrl-M again hides them, and again shows them.  Nothing is
// drawn unasked: a large proof can take long to draw and much memory.
// Code: Claude (Anthropic), for Joseph Vidal-Rosset.
//
// Drawn: bussproofs trees (\begin{prooftree} ... \end{prooftree}: G4+, G4m,
// nkt), Fitch proofs (\begin{fitch} ... \end{fitch}, with the parser and
// the SVG writer of tinker.html, which tinker-auto-patch.py exports as
// window.parseFitchProof and window.generateFitchSVG), the BethToBell
// trees (composer/b2b-tinker.js) and the countermodel trees of nkt and nkm
// (qtree, which MathJax cannot typeset: read back here and drawn by
// composer/b2b-tree.js).  Only the output of one query is read:
// each query of the console is a div.tinker-query whose class becomes
// "complete" (or "more") when it ends (tinker.js).
(function () {
  "use strict";

  var LATEX = /\\begin\{prooftree\}[\s\S]*?\\end\{prooftree\}|\\begin\{fitch\}[\s\S]*?\\end\{fitch\}/g;

  function skip(node) {
    var p = node.parentElement;
    return !p || p.closest(".tinker-auto, button, .query-header, .mathjax-proof-container");
  }

  // the text nodes of the answers of a query, with their offsets
  function textNodes(root) {
    var w = document.createTreeWalker(root, NodeFilter.SHOW_TEXT, null), n, out = [], pos = 0;
    while ((n = w.nextNode())) {
      if (skip(n)) continue;
      out.push({ node: n, start: pos });
      pos += n.data.length;
    }
    return { nodes: out, text: out.map(function (x) { return x.node.data; }).join("") };
  }

  // puts elem just after the character before offset end
  function insertAt(nodes, end, elem) {
    for (var i = nodes.length - 1; i >= 0; i--) {
      var x = nodes[i];
      if (x.start < end && end <= x.start + x.node.data.length) {
        var k = end - x.start, n = x.node;
        if (k < n.data.length) n.splitText(k);
        var after = n, marker = n.parentElement && n.parentElement.closest(".latex-section-marker");
        if (marker) after = marker;
        after.parentNode.insertBefore(elem, after.nextSibling);
        return true;
      }
    }
    return false;
  }

  // ---- the countermodel trees of nkt/nkm (qtree source, see nkt.pl) ----
  // \Tree [.{block} child ... ] where a child is [.{block} ... ] or a leaf
  // {block}; a block is a tabular of rows  n & $formula$ & $rule$ \\
  // and, last in a leaf, & $\times$ & closed: i,j \\ (or $\circ$, open)
  var QTREE = /--- Countermodel tree \(LaTeX, qtree\) ---[\s\S]*?% qtree: end/g;

  function qtreeParse(src) {
    var i = src.indexOf("\\Tree");
    if (i < 0) throw new Error("no \\Tree");
    i += 5;
    function ws() { while (i < src.length && /\s/.test(src[i])) i++; }
    function group() {        // {...} with nested braces
      if (src[i] !== "{") throw new Error("{ expected at " + i);
      var depth = 0, j = i;
      for (; j < src.length; j++) {
        if (src[j] === "\\") { j++; continue; }
        if (src[j] === "{") depth++;
        else if (src[j] === "}" && --depth === 0) break;
      }
      var g = src.slice(i + 1, j);
      i = j + 1;
      return g;
    }
    function node() {
      ws();
      if (src.startsWith("[.", i)) {
        i += 2;
        var label = group(), kids = [];
        for (;;) {
          ws();
          if (src[i] === "]") { i++; break; }
          kids.push(node());
        }
        return { label: label, kids: kids };
      }
      return { label: group(), kids: [] };
    }
    return node();
  }

  function qtreeBlock(label) {
    var body = label.replace(/^\s*\\begin\{tabular\}\[t\]\{rll\}/, "").replace(/\\end\{tabular\}\s*$/, "");
    var lines = [], mark = "inner";
    body.split(/\\\\\s*(?:\n|$)/).forEach(function (row) {
      if (!row.trim()) return;
      var c = row.split(" & ");
      if (c.length < 3) return;
      var n = c[0].trim(), f = c[1].trim(), r = c.slice(2).join(" & ").trim();
      var tex = function (x) { return x.replace(/^\$([\s\S]*)\$$/, "$1"); };
      if (!n) {
        if (/\\times/.test(f)) mark = "closed";
        else if (/\\circ/.test(f)) mark = "open";
        lines.push({ n: null, f: "\\text{" + r.replace(/[{}\\]/g, "") + "}", from: null });
        return;
      }
      lines.push({ n: n, f: tex(f), from: null, rule: "\\(" + tex(r) + "\\)" });
    });
    return { world: null, line: false, lines: lines, mark: mark, children: [] };
  }

  function qtreeTree(t) {
    var b = qtreeBlock(t.label);
    b.children = t.kids.map(qtreeTree);
    if (b.children.length && b.mark !== "closed" && b.mark !== "open") b.mark = "inner";
    return b;
  }

  function box(kind) {
    var d = document.createElement("div");
    d.className = "mathjax-proof-container tinker-auto tinker-auto-" + kind;
    return d;
  }

  function render(q) {
    var answers = q.querySelector(".query-answers");
    if (!answers) return;
    q.querySelectorAll(".tinker-auto").forEach(function (e) { e.remove(); });
    var tn = textNodes(answers), text = tn.text;
    var items = [], m;
    LATEX.lastIndex = 0;
    while ((m = LATEX.exec(text)) !== null) {
      var src = m[0], d;
      if (src.indexOf("\\begin{prooftree}") === 0) {
        d = box("tree");
        var inner = document.createElement("div");
        inner.textContent = "$$" + src + "$$";
        d.appendChild(inner);
      } else if (window.parseFitchProof && window.generateFitchSVG) {
        // the box of a fresh label (\boxed{s}, nkt): a thin frame, and the
        // lines of the SVG may overflow their cell, which is a little too
        // low for a framed letter
        var fsrc = src.replace(/\\boxed\{([^{}]*)\}/g, "\\bbox[2.5px,border:1px solid]{$1}");
        var lines = window.parseFitchProof(fsrc);
        if (!lines || !lines.length) continue;
        d = box("fitch");
        d.innerHTML = "<div>" + window.generateFitchSVG(lines)
          .replace(/<foreignObject /g, '<foreignObject overflow="visible" ') + "</div>";
      } else continue;
      items.push({ end: m.index + src.length, elem: d, redraw: null });
    }
    if (window.B2BTree) {
      QTREE.lastIndex = 0;
      while ((m = QTREE.exec(text)) !== null) {
        try {
          var qt = qtreeTree(qtreeParse(m[0]));
          var qd = box("qtree");
          qd.classList.add("b2b-tinker");
          var qh = document.createElement("h4");
          qh.textContent = "Countermodel tree";
          var qi = document.createElement("div");
          qd.appendChild(qh); qd.appendChild(qi);
          items.push({ end: m.index + m[0].length, elem: qd,
                       redraw: window.B2BTree.render(qt, qi, { numbers: true, tex: true }) });
        } catch (e) { console.error("tinker-auto: cannot read a countermodel tree:", e.message); }
      }
    }
    if (window.B2BTinker) {
      window.B2BTinker.blocksIn(text).forEach(function (b) {
        var d = box("b2b");
        d.classList.add("b2b-tinker");
        var h = document.createElement("h4");
        h.textContent = b.title.charAt(0).toUpperCase() + b.title.slice(1);
        var inner = document.createElement("div");
        d.appendChild(h); d.appendChild(inner);
        items.push({ end: b.end, elem: d, redraw: window.B2BTinker.draw(b, inner) });
      });
    }
    if (!items.length) return;
    // from the end, so that the offsets of the earlier items stay right
    items.sort(function (a, b) { return b.end - a.end; });
    var placed = items.filter(function (it) { return insertAt(tn.nodes, it.end, it.elem); });
    var elems = placed.map(function (it) { return it.elem; });
    typeset(elems, function () {
      placed.forEach(function (it) { if (it.redraw) it.redraw(); });
    }, 1);
  }

  // TeX left untypeset in an element (\( ... \) or $$ ... $$ outside the
  // output of MathJax)
  function untypeset(e) {
    var w = document.createTreeWalker(e, NodeFilter.SHOW_TEXT, null), n;
    while ((n = w.nextNode()))
      if (!n.parentElement.closest("mjx-container") && /\\\(|\$\$/.test(n.data)) return true;
    return false;
  }

  // one typesetting at a time, since calls that overlap can be lost; a
  // typesetting that does not end (a resource that does not load) holds
  // the next ones for 20 s at most; what is left untypeset is tried again
  function typeset(elems, done, retries) {
    queue = queue.then(function () {
      return Promise.race([
        MathJax.typesetPromise(elems),
        new Promise(function (ok) { setTimeout(ok, 20000); })
      ]);
    }).then(function () {
      var left = elems.filter(function (e) { return e.isConnected && untypeset(e); });
      if (left.length && retries > 0) typeset(left, done, retries - 1);
      else done();
    }, function (e) { console.error("MathJax:", e); done(); });
  }

  var queue = Promise.resolve();

  function whenMathJax(f, tries) {
    if (window.MathJax && MathJax.typesetPromise) f();
    else if ((tries || 0) < 40) setTimeout(function () { whenMathJax(f, (tries || 0) + 1); }, 250);
  }

  var LATEX_MARK = /\\begin\{prooftree\}|\\begin\{fitch\}|%%% BethToBell trees|% qtree: begin/;

  // the last query that has ended and has proofs in its output
  function lastQuery() {
    var qs = document.querySelectorAll(".tinker-query.complete, .tinker-query.more");
    for (var i = qs.length - 1; i >= 0; i--) {
      var a = qs[i].querySelector(".query-answers");
      if (a && LATEX_MARK.test(a.textContent)) return qs[i];
    }
    return null;
  }

  // Ctrl-M: draw the proofs of the last query, or hide them, or show them
  function toggle() {
    var q = lastQuery();
    if (!q) return;
    if (!q.querySelector(".tinker-auto")) {
      q.classList.remove("tinker-proofs-hidden");
      whenMathJax(function () {
        try { render(q); } catch (e) { console.error("tinker-auto:", e); }
      });
    } else {
      q.classList.toggle("tinker-proofs-hidden");
    }
  }

  // Invisible characters typed by accident in a query, such as a
  // non-breaking space (AltGr+Space on many keyboards, easy to type while
  // AltGr is still held after AltGr+2 for ~) or a zero-width space from a
  // paste: SWI-Prolog rejects some of them with "illegal_character", and
  // the query looks right.  They are replaced by an ordinary space, or
  // removed, as they are typed in the query field.
  var ODD_SPACE = /[\u00a0\u1680\u2000-\u200a\u202f\u205f\u3000]/g;
  var INVISIBLE = /[\u0000-\u0008\u000b\u000c\u000e-\u001f\u007f\u00ad\u200b-\u200d\u2060\ufeff]/g;

  function cleanInput(e) {
    var t = e.target;
    if (!t || t.tagName !== "INPUT" || !t.closest(".tinker-console")) return;
    var v = t.value;
    ODD_SPACE.lastIndex = 0; INVISIBLE.lastIndex = 0;
    if (!ODD_SPACE.test(v) && !INVISIBLE.test(v)) return;
    var pos = t.selectionStart, before = v.slice(0, pos);
    var clean = function (x) { return x.replace(ODD_SPACE, " ").replace(INVISIBLE, ""); };
    t.value = clean(v);
    var p = clean(before).length;
    try { t.setSelectionRange(p, p); } catch (err) {}
  }

  function start() {
    document.addEventListener("input", cleanInput, true);
    var style = document.createElement("style");
    style.textContent =
      ".tinker-auto { white-space: normal; }\n" +
      ".tinker-proofs-hidden .tinker-auto { display: none; }\n";
    document.head.appendChild(style);
    // before the handler of tinker.html (capture phase on window)
    window.addEventListener("keydown", function (e) {
      if ((e.ctrlKey || e.metaKey) && e.key && e.key.toLowerCase() === "m") {
        e.preventDefault();
        e.stopImmediatePropagation();
        toggle();
      }
    }, true);
  }

  if (document.readyState === "loading") document.addEventListener("DOMContentLoaded", start);
  else start();

  window.tinkerAutoRender = render;
})();
