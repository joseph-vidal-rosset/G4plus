// From what the user types to a G4+ query.
//
// Input: a formula, or a sequent "P1, P2 ⊢ C" (or "P1, P2 |- C"), in
// Unicode or ASCII: ¬ ~, ∧ &, ∨ |, → -> =>, ↔ <-> <=>, ⊥ #, ∀x ![x]:,
// ∃x ?[x]:, and = for equality.
// Output: "prove(F)." or "decide(F).", where a sequent becomes the
// implication (P1 & P2) => C, and every operator is surrounded by spaces:
// Prolog would otherwise read neighbouring symbols such as ]:? or =>~ as a
// single atom.
var G4 = (function () {
  "use strict";

  // one formula: Unicode and ASCII operators to G4+ syntax
  function formula(s) {
    var re = /<=>|<->|↔|=>|->|→|&|∧|\||∨|~|¬|#|⊥|=|∀\s*([a-z][A-Za-z0-9_]*)|∃\s*([a-z][A-Za-z0-9_]*)|!\s*\[\s*([a-z][A-Za-z0-9_]*)\s*\]\s*:|\?\s*\[\s*([a-z][A-Za-z0-9_]*)\s*\]\s*:/g;
    var out = s.replace(re, function (m, a1, e1, a2, e2) {
      if (a1 || a2) return " ![" + (a1 || a2) + "]: ";
      if (e1 || e2) return " ?[" + (e1 || e2) + "]: ";
      switch (m) {
        case "<=>": case "<->": case "↔": return " <=> ";
        case "=>": case "->": case "→": return " => ";
        case "&": case "∧": return " & ";
        case "|": case "∨": return " | ";
        case "~": case "¬": return " ~ ";
        case "#": case "⊥": return " # ";
        case "=": return " = ";
      }
      return m;
    });
    return out.replace(/\s+/g, " ").replace(/\(\s+/g, "(").replace(/\s+\)/g, ")").trim();
  }

  // split at the commas that are not inside parentheses or brackets
  function splitTop(s) {
    var parts = [], depth = 0, cur = "";
    for (var i = 0; i < s.length; i++) {
      var c = s[i];
      if (c === "(" || c === "[") depth++;
      if (c === ")" || c === "]") depth--;
      if (c === "," && depth === 0) { parts.push(cur); cur = ""; } else cur += c;
    }
    parts.push(cur);
    return parts.map(function (p) { return p.trim(); }).filter(function (p) { return p !== ""; });
  }

  // the whole input: a formula or a sequent
  function toFormula(text) {
    var t = text.replace(/\|-/g, "⊢");
    var k = t.indexOf("⊢");
    if (k < 0) return formula(t);
    var prems = splitTop(t.slice(0, k)).map(formula);
    var concl = formula(t.slice(k + 1));
    if (prems.length === 0) return concl;
    var ante = prems.length === 1 ? prems[0] : prems.map(function (p) { return "(" + p + ")"; }).join(" & ");
    return "(" + ante + ") => (" + concl + ")";
  }

  function query(text, command) {
    return (command || "prove") + "(" + toFormula(text) + ").";
  }

  // capital letters are read by Prolog as variables
  function capitals(text) {
    return /(^|[^A-Za-z0-9_])[A-Z]/.test(text.replace(/[∀∃]/g, " "));
  }

  return { formula: formula, toFormula: toFormula, query: query, capitals: capitals };
})();
if (typeof module !== "undefined") module.exports = G4;
