:- encoding(utf8).
% Appendix of "How Russell Had Already Refuted McTaggart" (JHAP, 2026).
% If one of these tests fails, the article is affected.

:- use_module(library(plunit)).
:- ensure_loaded(helpers).

:- begin_tests(appendix).

% A.9: consistency premiss derived from (Once) with trans<
test(once_gives_consistency_with_trans) :-
    proves("x : ¬P(Q ∧ FQ) ⊢ x : ¬(PQ ∧ FQ)", [trans]).
test(once_gives_consistency_tree_closes) :-
    closes("x : ¬P(Q ∧ FQ) ⊢ x : ¬(PQ ∧ FQ)", trans).
% ... but not in N(Kt) without trans<
test(once_consistency_not_in_kt) :-
    refuted("x : ¬P(Q ∧ FQ) ⊢ x : ¬(PQ ∧ FQ)", kt).
% the consistency premiss is not valid in Kt (nor in transitive frames)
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

% trans< is placed as in the article: just above the FE that discharges x < t
test(a9_trans_above_fe) :-
    nkt_parse("x : ¬P(Q ∧ FQ) ⊢ x : ¬(PQ ∧ FQ)", Ps, C),
    nkt_prove(Ps, C, [trans], P),
    once(( sub_term(rule(fE(_), _, [_, Sub], _), P),
           Sub = rule(trans, lf(x, bot), _, _) )).

% the countermodel tree has an open branch exactly when a countermodel exists
test(trees_agree, [forall(tree_case(S, F))]) :-
    nkt_parse(S, Ps, C),
    nkt_countermodel(Ps, C, F, 7, R),
    nkt_tree(Ps, C, F, 7, T),
    (   R = countermodel(_) -> nkt:tr_has_open(T) ; \+ nkt:tr_has_open(T) ).

tree_case("x : ¬P(Q ∧ FQ) ⊢ x : ¬(PQ ∧ FQ)", trans).
tree_case("x : ¬P(Q ∧ FQ) ⊢ x : ¬(PQ ∧ FQ)", kt).
tree_case("b : ¬(PQ ∧ FQ), d < b, b < c ⊢ b : ¬Q", kt).
tree_case("b : ¬(PQ ∧ FQ), d < b, b < c ⊢ b : ¬Q", kl).
tree_case("b : ¬P(Q ∧ FQ), d < b, b < c ⊢ b : ¬Q", kl).
tree_case("⊢ x : ¬(PQ ∧ FQ)", trans).

% the qtree countermodel tree: delimited block, balanced tabulars and
% brackets, no blank line (a blank line breaks \Tree)
test(latex_tree, [forall(tree_case(S, F))]) :-
    nkt_parse(S, Ps, C), nkt_tree(Ps, C, F, 7, T), nkt_tree_latex(T, L),
    sub_string(L, 0, _, _, "% qtree: begin"),
    sub_string(L, _, _, 0, "% qtree: end\n"),
    once(sub_string(L, _, _, _, "\\Tree [.")),
    \+ sub_string(L, _, _, _, "\n\n"),
    aggregate_all(count, sub_string(L, _, _, _, "\\begin{tabular}"), NB),
    aggregate_all(count, sub_string(L, _, _, _, "\\end{tabular}"), NE),
    NB =:= NE, NB > 0,
    aggregate_all(count, sub_string(L, _, _, _, "[."), NO),
    aggregate_all(count, sub_string(L, _, _, _, "]\n"), NC),
    NO =:= NC.

:- end_tests(appendix).
