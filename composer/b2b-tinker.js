// BethToBell in SWI-Tinker: draws the trees whose LaTeX source (qtree)
// prove/1 of the BethToBell demo writes in the console.
// Code: Claude (Anthropic), for Joseph Vidal-Rosset.
//
// The console holds, after "%%% BethToBell trees", blocks
//     % BethToBell: <title>
//     \Tree [.{...} ... ]
// written by bethtobell.pl (console_latex/2).  The qtree source is read
// back into the tree structure of b2b-tree.js, and MathJax (already loaded
// by SWI-Tinker) typesets the formulas.  tinker-auto.js calls
// B2BTinker.blocksIn and B2BTinker.draw to draw each tree below its source
// when a query ends; renderB2BTrees() draws those of the last run in one
// box at the end of the console.
(function () {
  "use strict";

  // ------------------------------------------------------------ qtree reader
  function skipWs(s, i) { while (i < s.length && /\s/.test(s[i])) i++; return i; }

  // a {...} group at s[i]: its content and the index after it
  function group(s, i) {
    var depth = 0, j = i;
    for (; j < s.length; j++) {
      var c = s[j];
      if (c === "\\") { j++; continue; }
      if (c === "{") depth++;
      else if (c === "}") { depth--; if (depth === 0) return { text: s.slice(i + 1, j), end: j + 1 }; }
    }
    throw new Error("unbalanced braces");
  }

  // [.{label} child ... ] at s[i]
  function tree(s, i) {
    i = skipWs(s, i + 2);                       // after "[."
    var g = group(s, i), kids = [];
    i = g.end;
    for (;;) {
      i = skipWs(s, i);
      if (s[i] === "]") return { label: g.text, kids: kids, end: i + 1 };
      if (s[i] === "[") { var t = tree(s, i); kids.push(t); i = t.end; }
      else if (s[i] === "{") { var l = group(s, i); kids.push({ label: l.text, kids: [] }); i = l.end; }
      else throw new Error("unexpected '" + s[i] + "' in the qtree source");
    }
  }

  // the rows of a tabular, split at the top-level \\
  function rows(t) {
    var m = t.match(/^\\begin\{tabular\}\[t\]\{c\}([\s\S]*)\\end\{tabular\}$/);
    if (!m) return null;
    var body = m[1], out = [], depth = 0, start = 0;
    for (var j = 0; j < body.length; j++) {
      var c = body[j];
      if (c === "{") depth++;
      else if (c === "}") depth--;
      else if (c === "\\") {
        if (body[j + 1] === "\\" && depth === 0) { out.push(body.slice(start, j)); start = j + 2; j++; }
        else j++;
      }
    }
    out.push(body.slice(start));
    return out.map(function (r) { return r.trim(); });
  }

  // $...$ (LaTeX source) -> \( ... \) (MathJax in SWI-Tinker)
  function math(t) { return t.replace(/\$([^$]*)\$/g, "\\($1\\)"); }

  var MARKS = {
    "$\\times$": "closed", "$\\odot$": "chosen", "$\\circ$": "open", "$\\vdots$": "limit",
    "$\\circlearrowleft$": "loop", "$\\circlearrowleft\\ \\odot$": "loop_chosen"
  };
  var LINE = /^(?:\{\\scriptsize (\d+)\.\}\\ )?\$([^$]*)\$(\\ \\checkmark)?(?:\\ \{\\scriptsize\(\$([^$]*)\$ new\)\})?(?:\\ \{\\scriptsize \[(.*)\]\})?$/;

  function newNode(line) { return { world: null, line: line, lines: [], mark: "inner", children: [] }; }

  // a block of a refutation tree: a node, or a chain of nodes when a
  // single-prong fork was written in the block (a \hline inside it)
  function block(t) {
    var rs = rows(t);
    if (!rs) throw new Error("not a BethToBell block");
    var top = newNode(false), cur = top;
    rs.forEach(function (r) {
      if (r === "" || r === "\\strut") return;
      if (r.indexOf("\\hline") === 0) {
        if (cur.lines.length || cur.world) {
          var nx = newNode(true);
          cur.mark = "fork"; cur.children = [nx]; cur = nx;
        } else cur.line = true;
        r = r.slice(6).trim();
        if (r === "") return;
      }
      var w = r.match(/^\{\\scriptsize \$\\mathit\{sk\}_\{(\d+)\}\$\}$/);
      if (w) { cur.world = "sk" + w[1]; return; }
      if (MARKS[r]) { cur.mark = MARKS[r]; return; }
      var lp = r.match(/^\{\\scriptsize loop: ([\s\S]*)\}$/);
      if (lp) { cur.loop = [math(lp[1])]; return; }
      var m = r.match(LINE);
      if (!m) throw new Error("unexpected row: " + r);
      var rule = null, from = null;
      if (m[5]) {
        var rf = m[5].match(/^(.*?)\s+(\d+)$/);
        if (rf) { rule = rf[1]; from = +rf[2]; } else rule = m[5];
      }
      cur.lines.push({ n: m[1] ? +m[1] : null, f: m[2], chk: !!m[3], "new": m[4] || null,
                       rule: rule === null ? null : math(rule), from: from,
                       trans: rule === "transp." });
    });
    return { top: top, last: cur };
  }

  function refTree(t) {
    var b = block(t.label);
    if (t.kids.length) {
      b.last.mark = b.last.mark === "fork" ? "fork" : "inner";
      b.last.children = t.kids.map(refTree);
    }
    return b.top;
  }

  // a Kripke countermodel: {$\mathit{sk}_{N} : ...$}
  function kripkeTree(t) {
    var m = t.label.match(/^\$\\mathit\{sk\}_\{(\d+)\} : ([\s\S]*)\$$/);
    if (!m) throw new Error("not a countermodel node");
    return { world: "sk" + m[1], line: false, mark: "inner",
             lines: [{ n: null, f: m[2], from: null }],
             children: t.kids.map(kripkeTree) };
  }

  // ------------------------------------------------------------ rendering
  function blocks(text) {
    var start = text.lastIndexOf("%%% BethToBell trees");
    if (start < 0) return [];
    var part = text.slice(start), out = [], re = /% BethToBell: ([^\n%\\]+?)\s*\\Tree\s*(?=\[)/g, m;
    while ((m = re.exec(part)) !== null) {
      try {
        var t = tree(part, re.lastIndex);
        out.push({ title: m[1].trim(), tree: t });
        re.lastIndex = t.end;
      } catch (e) { console.error("BethToBell: cannot read a tree:", e.message); }
    }
    return out;
  }

  // every tree of a text, with the position where its source ends
  function blocksIn(text) {
    var out = [], re = /% BethToBell: ([^\n%\\]+?)\s*\\Tree\s*(?=\[)/g, m;
    if (text.indexOf("%%% BethToBell trees") < 0) return out;
    while ((m = re.exec(text)) !== null) {
      try {
        var t = tree(text, re.lastIndex);
        out.push({ title: m[1].trim(), tree: t, end: t.end });
        re.lastIndex = t.end;
      } catch (e) { console.error("BethToBell: cannot read a tree:", e.message); }
    }
    return out;
  }

  // draws one block into the element d; returns the function to call once
  // MathJax has typeset d
  function draw(b, d) {
    var kripke = /countermodel/.test(b.title);
    try {
      var t = kripke ? kripkeTree(b.tree) : refTree(b.tree);
      return B2BTree.render(t, d, { numbers: true, tex: true, kripke: kripke });
    } catch (e) {
      d.textContent = "(cannot draw this tree: " + e.message + ")";
      return function () {};
    }
  }

  function titleCase(s) { return s.charAt(0).toUpperCase() + s.slice(1); }

  function renderB2BTrees() {
    var consoleDiv = document.querySelector(".tinker-console");
    if (!consoleDiv || typeof B2BTree === "undefined") return;
    var old = document.getElementById("b2b-trees");
    if (old) old.remove();
    var bs = blocks(consoleDiv.textContent || "");
    if (!bs.length) return;
    var box = document.createElement("div");
    box.id = "b2b-trees";
    box.className = "mathjax-proof-container b2b-tinker";
    var redraws = [];
    bs.forEach(function (b) {
      var h = document.createElement("h4");
      h.textContent = titleCase(b.title);
      box.appendChild(h);
      var d = document.createElement("div");
      box.appendChild(d);
      var kripke = /countermodel/.test(b.title);
      try {
        var t = kripke ? kripkeTree(b.tree) : refTree(b.tree);
        redraws.push(B2BTree.render(t, d, { numbers: true, tex: true, kripke: kripke }));
      } catch (e) {
        d.textContent = "(cannot draw this tree: " + e.message + ")";
      }
    });
    consoleDiv.appendChild(box);
    var done = function () { redraws.forEach(function (r) { r(); }); };
    if (window.MathJax && MathJax.typesetPromise) MathJax.typesetPromise([box]).then(done, done);
    else done();
  }

  if (typeof window !== "undefined") {
    window.renderB2BTrees = renderB2BTrees;
    window.B2BTinker = { blocksIn: blocksIn, draw: draw };
  }

  if (typeof module !== "undefined") module.exports = { blocks: blocks, refTree: refTree, kripkeTree: kripkeTree };
})();
