#!/usr/bin/env python3
r"""Teach SWI-Tinker (tinker.html) to draw, on demand (Ctrl-M), the proofs
of the last query, each one below its LaTeX source (composer/tinker-auto.js):
loads tinker-auto.js, exports the Fitch parser and SVG writer of
tinker.html for it, and drops the message about Ctrl-M in the console.
Run after b2b-tinker-patch.py.

Usage:  sudo python3 nkt/tinker/tinker-auto-patch.py TINKER_DIR/tinker.html
Idempotent; the first run keeps a backup tinker.html.bak-auto.
Code: Claude (Anthropic), for Joseph Vidal-Rosset.
"""
import shutil, sys

MARK = "tinker-auto.js"
EDITS = [   # (old, new, required)
    ("</head>",
     """  <!-- the proofs of the last query, drawn on demand -->
  <script src="composer/tinker-auto.js"></script>
</head>""", True),
    ("""    window.convertProofToPNG = convertProofToPNG;""",
     """    window.convertProofToPNG = convertProofToPNG;
    window.parseFitchProof = parseFitchProof;     // for composer/tinker-auto.js
    window.generateFitchSVG = generateFitchSVG;""", True),
    ("""    console.log('🎨 MathJax is in MANUAL mode -- press Ctrl+M or Cmd+M to toggle it');\n""", "", False),
    ("// ===== MANUAL MathJax CONTROL, via Ctrl+M =====",
     "// ===== MathJax on demand (composer/tinker-auto.js handles the key first) =====", False),
    ("so Ctrl-M simply stops responding with nothing in the console.",
     "so the proofs are simply not drawn, with nothing in the console.", False),
    ("<!-- BethToBell: Ctrl-M draws the refutation trees -->",
     "<!-- BethToBell: the refutation trees -->", False),
]

def main(path):
    s = open(path, encoding="utf-8").read()
    if MARK in s:
        print("tinker.html already loads tinker-auto.js: nothing to do")
        return
    for old, new, req in EDITS:
        if req and s.count(old) != 1:
            sys.exit("tinker-auto-patch: text not found once in %s:\n%s" % (path, old))
    shutil.copy(path, path + ".bak-auto")
    for old, new, req in EDITS:
        s = s.replace(old, new)
    open(path, "w", encoding="utf-8").write(s)
    print("tinker.html: the proofs of the last query are drawn on demand (backup: tinker.html.bak-auto)")

if __name__ == "__main__":
    main(sys.argv[1])
