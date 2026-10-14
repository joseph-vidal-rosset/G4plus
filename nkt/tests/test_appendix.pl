:- encoding(utf8).
% Appendix of "How Russell Had Already Refuted McTaggart" (JHAP, 2026).
% If one of these tests fails, the article is affected.

:- use_module(library(plunit)).
:- ensure_loaded(helpers).

:- begin_tests(appendix).

% A.9: consistency premise derived from (Once) with trans<
test(once_gives_consistency_with_trans) :-
    proves("x : ¬P(Q ∧ FQ) ⊢ x : ¬(PQ ∧ FQ)", [trans]).
test(once_gives_consistency_tree_closes) :-
    closes("x : ¬P(Q ∧ FQ) ⊢ x : ¬(PQ ∧ FQ)", trans).
% ... but not in N(Kt) without trans<
test(once_consistency_not_in_kt) :-
    refuted("x : ¬P(Q ∧ FQ) ⊢ x : ¬(PQ ∧ FQ)", kt).
% the consistency premise is not valid in Kt (nor in transitive frames)
test(consistency_not_valid) :-
    refuted("⊢ x : ¬(PQ ∧ FQ)", kt),
    refuted("⊢ x : ¬(PQ ∧ FQ)", trans).

% A.5: McTaggart's derivation, with ∧I_TL
test(mctaggart_with_tl) :-
    proves("b : ¬(PQ ∧ FQ), d < b, b < c ⊢ b : ¬Q", [tl]).

% A.6 / A.7: countermodel d < b < c, Q true at b only
test(mctaggart_countermodel_kt) :-
    refuted("b : ¬(PQ ∧ FQ), d < b, b < c ⊢ b : ¬Q", kt).
test(mctaggart_countermodel_kl) :-
    nkt_parse("b : ¬(PQ ∧ FQ), d < b, b < c ⊢ b : ¬Q", Ps, C),
    nkt_countermodel(Ps, C, kl, 7, countermodel(model(W, R, V, _))),
    W == [b, c, d],
    R == [b-c, d-b, d-c],
    V == ['Q'-[b]].
test(mctaggart_no_proof_without_tl, [fail]) :-
    proves("b : ¬(PQ ∧ FQ), d < b, b < c ⊢ b : ¬Q", [system(kl), max_depth(12)]).

% A.9: fuller proof, (Once) at b, Δb as lemma
test(fuller_proof_with_lemma) :-
    proves("b : ¬P(Q ∧ FQ), d < b, b < c ⊢ b : ¬Q",
           [trans, tl, lemma("b : ¬(PQ ∧ FQ)")]).
test(fuller_countermodel_kl) :-
    refuted("b : ¬P(Q ∧ FQ), d < b, b < c ⊢ b : ¬Q", kl).

% A.8: with ∧I_TL, a change b : p, c : ¬p yields anything anywhere
test(tl_explosion) :-
    proves("b : Q, c : ¬Q ⊢ x : R", [tl]).

:- end_tests(appendix).
