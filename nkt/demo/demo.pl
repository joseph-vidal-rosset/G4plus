:- encoding(utf8).
:- use_module('../nkt').
demo :- nkt_html('appendix-demo.html', [
  entry('A.9 — Consistency premise from (Once), with trans&lt;',
        "x : ¬P(Q ∧ FQ) ⊢ x : ¬(PQ ∧ FQ)", [trans]),
  entry('A.9 — Same sequent in N(Kt) without trans&lt;',
        "x : ¬P(Q ∧ FQ) ⊢ x : ¬(PQ ∧ FQ)", []),
  entry('A.5 — McTaggart’s derivation with ∧I<sub>TL</sub>',
        "b : ¬(PQ ∧ FQ), d < b, b < c ⊢ b : ¬Q", [tl]),
  entry('A.6/A.7 — Without ∧I<sub>TL</sub>, in N(Kl): countermodel',
        "b : ¬(PQ ∧ FQ), d < b, b < c ⊢ b : ¬Q", [system(kl)]),
  entry('A.9 — Fuller proof: (Once) at b, with Δ<sub>b</sub> as lemma',
        "b : ¬P(Q ∧ FQ), d < b, b < c ⊢ b : ¬Q", [trans, tl, lemma("b : ¬(PQ ∧ FQ)")])]).
