// SWI-Tinker: draws the proofs of a query as soon as the query ends, each
// one just below its LaTeX source, so that the summary printed after the
// proofs stays last.  Code: Claude (Anthropic), for Joseph Vidal-Rosset.
//
// Drawn: bussproofs trees (\begin{prooftree} ... \end{prooftree}: G4+, G4m,
// nkt), Fitch proofs (\begin{fitch} ... \end{fitch}, with the parser and
// the SVG writer of tinker.html, which tinker-auto-patch.py exports as
// window.parseFitchProof and window.generateFitchSVG), and the BethToBell
// trees (composer/b2b-tinker.js).  Only the output of the query that has
// just ended is read: each query of the console is a div.tinker-query whose
// class becomes "complete" (or "more") when it ends (tinker.js).
// Ctrl-M (Cmd-M) hides and shows the drawings.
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
        var lines = window.parseFitchProof(src);
        if (!lines || !lines.length) continue;
        d = box("fitch");
        d.innerHTML = "<div>" + window.generateFitchSVG(lines) + "</div>";
      } else continue;
      items.push({ end: m.index + src.length, elem: d, redraw: null });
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

  var pending = new Map();
  function schedule(q) {
    clearTimeout(pending.get(q));
    pending.set(q, setTimeout(function () {
      pending.delete(q);
      whenMathJax(function () {
        try { render(q); } catch (e) { console.error("tinker-auto:", e); }
      });
    }, 150));
  }

  function ended(q) {
    return q.classList.contains("complete") || q.classList.contains("more");
  }

  function start() {
    var style = document.createElement("style");
    style.textContent =
      ".tinker-auto { white-space: normal; }\n" +
      ".tinker-proofs-hidden .tinker-auto { display: none; }\n";
    document.head.appendChild(style);
    new MutationObserver(function (records) {
      records.forEach(function (r) {
        var q = r.target;
        if (q.classList && q.classList.contains("tinker-query") && ended(q)) schedule(q);
      });
    }).observe(document.body, { attributes: true, attributeFilter: ["class"], subtree: true });
    // Ctrl-M (Cmd-M): hide or show the drawings, before the handler of
    // tinker.html (capture phase on window)
    window.addEventListener("keydown", function (e) {
      if ((e.ctrlKey || e.metaKey) && e.key && e.key.toLowerCase() === "m") {
        e.preventDefault();
        e.stopImmediatePropagation();
        document.body.classList.toggle("tinker-proofs-hidden");
      }
    }, true);
  }

  if (document.readyState === "loading") document.addEventListener("DOMContentLoaded", start);
  else start();

  window.tinkerAutoRender = render;
})();
