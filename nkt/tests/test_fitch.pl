:- encoding(utf8).
% Fitch output: every reference must point to an earlier line that is
% still visible (its subproof not closed), every range I-J to a closed
% subproof opened just inside the current level.

:- use_module(library(plunit)).
:- ensure_loaded(helpers).

fitch_case("x : ¬P(Q ∧ FQ) ⊢ x : ¬(PQ ∧ FQ)", [trans]).
fitch_case("b : ¬(PQ ∧ FQ), d < b, b < c ⊢ b : ¬Q", [tl]).
fitch_case("b : ¬P(Q ∧ FQ), d < b, b < c ⊢ b : ¬Q", [trans, tl, lemma("b : ¬(PQ ∧ FQ)")]).
fitch_case("⊢ x : Q → GPQ", []).
fitch_case("⊢ x : GQ → GGQ", [trans]).
fitch_case("⊢ x : ¬F¬Q → GQ", []).
fitch_case("⊢ x : ((Q → R) → Q) → Q", []).
fitch_case("⊢ x : FQ ∧ FR → F(Q ∧ R) ∨ F(Q ∧ FR) ∨ F(FQ ∧ R)", [system(kl)]).
fitch_case("⊢ x : PFQ → Q ∨ PQ ∨ FQ", [system(kl)]).
fitch_case("b : Q, c : ¬Q ⊢ x : R", [tl]).
fitch_case("⊢ b : F(A ∨ ¬A)", [system(kl), ser_r]).
fitch_case("⊢ b : HQ → PQ", [system(kl), ser_l]).
fitch_case("⊢ b : FQ → FFQ", [system(kl), dens]).
fitch_case("⊢ b : HHQ → HQ", [system(kl), dens]).

fitch_lines(S, O, Lines) :-
    norm(O, O1), nkt_parse(S, Ps, C), nkt_prove(Ps, C, O1, P),
    nkt_fitch_lines(Ps, P, Lines).

line(Ls, N, D, R) :- member(fl(N, D, R, _, _, _), Ls), !.

opens(R) :- memberchk(R, [hyp, hyp_first]).

% line K visible from line N
visible(Ls, K, N) :-
    K < N,
    line(Ls, K, DK, _), line(Ls, N, DN, _),
    DK =< DN,
    \+ ( member(fl(M, DM, RM, _, _, _), Ls), M > K, M =< N,
         ( DM < DK ; DM =:= DK, opens(RM), \+ hyp_group(Ls, K, M) ) ).

% K and M belong to the same group of hypotheses
hyp_group(Ls, K, M) :-
    line(Ls, M, _, RM), memberchk(RM, [hyp_mid, hyp_last]),
    \+ ( member(fl(X, _, RX, _, _, _), Ls), X > K, X =< M, opens(RX) ).

range_ok(Ls, I, J, N) :-
    I =< J, J < N,
    line(Ls, I, DI, RI), opens(RI),
    line(Ls, N, DN, _), DI =:= DN + 1,
    forall(( member(fl(M, DM, RM, _, _, _), Ls), M > I, M =< J ),
           ( DM >= DI, \+ ( DM =:= DI, opens(RM) ) )).

refs_ok(Ls) :-
    forall(member(fl(N, _, _, _, _, j(_, Refs)), Ls),
           forall(member(X, Refs),
                  ( X = I-J -> range_ok(Ls, I, J, N) ; visible(Ls, X, N) ))).

:- begin_tests(fitch).

test(references, [forall(fitch_case(S, O))]) :-
    fitch_lines(S, O, Ls),
    refs_ok(Ls).

% A.9: x : PQ and x : FQ are both derived before the subproof of PE
test(a9_both_conjuncts_outside) :-
    fitch_lines("x : ¬P(Q ∧ FQ) ⊢ x : ¬(PQ ∧ FQ)", [trans], Ls),
    memberchk(fl(_, 2, plain, lf(x, f(at('Q'))), _, _), Ls),
    memberchk(fl(_, 2, plain, lf(x, p(at('Q'))), _, _), Ls).

:- end_tests(fitch).
