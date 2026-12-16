#!/usr/bin/env python3
r"""Teach SWI-Tinker (tinker.html) to draw the BethToBell trees: loads
composer/b2b-tree.css, composer/b2b-tree.js and composer/b2b-tinker.js,
and calls renderB2BTrees() where the bussproofs proofs are rendered on
demand (tinker-auto-patch.py then draws everything when a query ends).
The trees are taken from the LaTeX (qtree) that prove/1 of the BethToBell
demo (examples/bethtobell.pl) writes in the console.

Usage:  sudo python3 nkt/tinker/b2b-tinker-patch.py TINKER_DIR/tinker.html
Idempotent; the first run keeps a backup tinker.html.bak-b2b.
Code: Claude (Anthropic), for Joseph Vidal-Rosset.
"""
import shutil, sys

MARK = "b2b-tinker.js"
EDITS = [
    ("</head>",
     """  <!-- BethToBell: the refutation trees -->
  <link rel="stylesheet" href="composer/b2b-tree.css">
  <script src="composer/b2b-tree.js"></script>
  <script src="composer/b2b-tinker.js"></script>
</head>"""),
    ("""          renderBussproofsWithMathJax();
          mathJaxCurrentlyVisible = true;""",
     """          renderBussproofsWithMathJax();
          if (window.renderB2BTrees) window.renderB2BTrees();
          mathJaxCurrentlyVisible = true;"""),
]

def main(path):
    s = open(path, encoding="utf-8").read()
    if MARK in s:
        print("tinker.html already draws the BethToBell trees: nothing to do")
        return
    for old, new in EDITS:
        if s.count(old) != 1:
            sys.exit("b2b-tinker-patch: text not found once in %s:\n%s" % (path, old))
    shutil.copy(path, path + ".bak-b2b")
    for old, new in EDITS:
        s = s.replace(old, new)
    open(path, "w", encoding="utf-8").write(s)
    print("tinker.html: draws the BethToBell trees (backup: tinker.html.bak-b2b)")

if __name__ == "__main__":
    main(sys.argv[1])
