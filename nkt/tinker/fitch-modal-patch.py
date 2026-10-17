#!/usr/bin/env python3
r"""Teach the Fitch renderer of SWI-Tinker (tinker.html) Klüwer's command
\fitchmodalh{op}: a hypothesis line (like \fh) whose subproof carries the
operator op in the margin, to the left of its vertical line, as in Fitch's
strict subproofs (Symbolic Logic, 1952, section 11.3). Also keeps the
space between a rule name and its line numbers, which MathJax drops
(trans 2,3 was shown as trans2,3).

Usage:  sudo python3 nkt/tinker/fitch-modal-patch.py TINKER_DIR/tinker.html
Idempotent; the first run keeps a backup tinker.html.bak-fitch-modal.
"""
import shutil, sys

MARK = "fitchmodalh"
EDITS = [
    # parseFitchLine: read \fitchmodalh{op} as \fh, and remember op
    (r"""      line = line.trim();
      if (!line || line === '') return null;
""",
     r"""      line = line.trim();
      if (!line || line === '') return null;

      // Klüwer's \fitchmodalh{op}: a hypothesis (\fh) with op in the margin
      let modal = null;
      const modalMatch = line.match(/\\fitchmodalh\{((?:[^{}]|\{[^{}]*\})*)\}/);
      if (modalMatch) {
        modal = modalMatch[1].trim();
        line = line.replace(modalMatch[0], '\\fh ');
      }
"""),
    # the space before the line numbers of a justification
    (r"""      justification = justification
        .replace(/\$/g, '')
        .replace(/\\\\/g, '')
        .trim();""",
     r"""      justification = justification
        .replace(/\$/g, '')
        .replace(/\\\\/g, '')
        .trim()
        .replace(/\s+(?=[0-9][0-9,\-]*$)/, '\\;');"""),
    (r"""      return { indentLevel, hasFlag, isPremise, formula, justification };""",
     r"""      return { indentLevel, hasFlag, isPremise, formula, justification, modal };"""),
    # generateFitchSVG: draw op left of the vertical line of its subproof
    (r"""        // FORMULE via foreignObject
        const xFormula = xBase;""",
     r"""        // Operator of a strict subproof (\fitchmodalh), left of its vertical line
        if (line.modal) {
          const xm = X_START + ((line.indentLevel - 1) * INDENT_WIDTH) - 16;
          svg += `<foreignObject x="${xm}" y="${y - 20}" width="16" height="25">
            <div xmlns="http://www.w3.org/1999/xhtml" style="font-size: 16px;">\\(${line.modal}\\)</div>
          </foreignObject>`;
        }

        // FORMULE via foreignObject
        const xFormula = xBase;"""),
]

def main(path):
    s = open(path, encoding="utf-8").read()
    if MARK in s:
        print("tinker.html already knows \\fitchmodalh: nothing to do")
        return
    for old, new in EDITS:
        if s.count(old) != 1:
            sys.exit("fitch-modal-patch: expected text not found; tinker.html left unchanged")
    shutil.copy2(path, path + ".bak-fitch-modal")
    for old, new in EDITS:
        s = s.replace(old, new)
    open(path, "w", encoding="utf-8").write(s)
    print("tinker.html patched (backup: tinker.html.bak-fitch-modal)")

if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("usage: fitch-modal-patch.py TINKER_DIR/tinker.html")
    main(sys.argv[1])
