#!/usr/bin/env python3
r"""Teach SWI-Tinker (tinker.html) to draw the proofs of each query as soon
as it ends, each one below its LaTeX source (composer/tinker-auto.js):
loads tinker-auto.js, exports the Fitch parser and SVG writer of
tinker.html for it, and drops the old messages about drawing on demand.
Run after b2b-tinker-patch.py.

Usage:  sudo python3 nkt/tinker/tinker-auto-patch.py TINKER_DIR/tinker.html
Idempotent; the first run keeps a backup tinker.html.bak-auto.
Code: Claude (Anthropic), for Joseph Vidal-Rosset.
"""
import shutil, sys

MARK = "tinker-auto.js"
EDITS = [   # (old, new, required)
    ("</head>",
     """  <!-- the proofs of each query are drawn when it ends -->
  <script src="composer/tinker-auto.js"></script>
</head>""", True),
    ("""    window.convertProofToPNG = convertProofToPNG;""",
     """    window.convertProofToPNG = convertProofToPNG;
    window.parseFitchProof = parseFitchProof;     // for composer/tinker-auto.js
    window.generateFitchSVG = generateFitchSVG;""", True),
    ("""    console.log('🎨 MathJax is in MANUAL mode -- press Ctrl+M or Cmd+M to toggle it');\n""", "", False),
    ("// ===== MANUAL MathJax CONTROL, via Ctrl+M =====",
     "// ===== MathJax on demand (the drawings of composer/tinker-auto.js come first) =====", False),
    ("so Ctrl-M simply stops responding with nothing in the console.",
     "so the proofs are simply not drawn, with nothing in the console.", False),
    ("<!-- BethToBell: Ctrl-M draws the refutation trees -->",
     "<!-- BethToBell: the refutation trees -->", False),
]

def main(path):
    s = open(path, encoding="utf-8").read()
    if MARK in s:
        print("tinker.html already draws the proofs when a query ends: nothing to do")
        return
    for old, new, req in EDITS:
        if req and s.count(old) != 1:
            sys.exit("tinker-auto-patch: text not found once in %s:\n%s" % (path, old))
    shutil.copy(path, path + ".bak-auto")
    for old, new, req in EDITS:
        s = s.replace(old, new)
    open(path, "w", encoding="utf-8").write(s)
    print("tinker.html: the proofs are drawn when a query ends (backup: tinker.html.bak-auto)")

if __name__ == "__main__":
    main(sys.argv[1])
