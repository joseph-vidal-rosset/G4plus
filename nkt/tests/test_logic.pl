:- encoding(utf8).
% Theorems and non-theorems of Kt, Kt + transitivity, Kl.

:- use_module(library(plunit)).
:- ensure_loaded(helpers).

:- begin_tests(kt).

test(k_g)      :- proves("⊢ x : G(Q → R) → (GQ → GR)", []).
test(k_h)      :- proves("⊢ x : H(Q → R) → (HQ → HR)", []).
test(gp)       :- proves("⊢ x : Q → GPQ", []).
test(hf)       :- proves("⊢ x : Q → HFQ", []).
test(dual_g1)  :- proves("⊢ x : GQ → ¬F¬Q", []).
test(dual_g2)  :- proves("⊢ x : ¬F¬Q → GQ", []).
test(dual_h1)  :- proves("⊢ x : HQ → ¬P¬Q", []).
test(dual_h2)  :- proves("⊢ x : ¬P¬Q → HQ", []).
test(peirce)   :- proves("⊢ x : ((Q → R) → Q) → Q", []).
test(and_comm) :- proves("⊢ x : Q ∧ R → R ∧ Q", []).
test(f_and)    :- proves("⊢ x : F(Q ∧ R) → FQ ∧ FR", []).
test(gp_tree)  :- closes("⊢ x : Q → GPQ", kt).

test(not_4g)     :- refuted("⊢ x : GQ → GGQ", kt).
test(not_ffq)    :- refuted("⊢ x : FFQ → FQ", kt).
test(not_and_f)  :- refuted("⊢ x : FQ ∧ FR → F(Q ∧ R)", kt).

% disjunctions A ∨ B (¬A → B) with a tense disjunct: the hypothesis
% ¬A → PB is used forwards (→E), and PB is then eliminated (0.13.4)
test(or_past_1) :- proves("⊢ x : Q → ¬((¬Q ∧ ¬FQ) ∨ P(¬Q ∧ ¬FQ))", []).
test(or_past_2) :- proves("⊢ x : ¬Q ∧ ¬FQ → (¬Q ∧ ¬FQ) ∨ P(¬Q ∧ ¬FQ)", []).
test(or_past_3) :- proves("⊢ x : (Q ∨ R) ∨ P(Q ∨ R) → (Q ∨ PQ) ∨ (R ∨ PR)", []).
test(or_past_4) :- proves("⊢ x : (Q ∨ PQ) ∨ (R ∨ PR) → (Q ∨ R) ∨ P(Q ∨ R)", []).
test(or_past_5) :- proves("⊢ x : ¬(Q ∨ PQ) → ¬Q ∧ ¬PQ", []).
test(or_past_6) :- refuted("⊢ x : (Q ∨ PQ) ∨ P(Q ∨ PQ) → Q ∨ PQ", kt).
test(or_past_7) :- proves("⊢ x : (Q ∨ PQ) ∨ P(Q ∨ PQ) → Q ∨ PQ", [trans]).
test(not_soft_5) :- refuted("⊢ x : ¬Q ∧ ¬FQ → P¬FQ", kt).
:- end_tests(kt).

:- begin_tests(transitive).

test(four_g)   :- proves("⊢ x : GQ → GGQ", [trans]).
test(four_f)   :- proves("⊢ x : FFQ → FQ", [trans]).
test(pq_gpq)   :- proves("⊢ x : PQ → GPQ", [trans]).
test(not_linear) :-
    refuted("⊢ x : FQ ∧ FR → F(Q ∧ R) ∨ F(Q ∧ FR) ∨ F(FQ ∧ R)", trans).

:- end_tests(transitive).

:- begin_tests(linear).

test(lin_future) :-
    proves("⊢ x : FQ ∧ FR → F(Q ∧ R) ∨ F(Q ∧ FR) ∨ F(FQ ∧ R)", [system(kl)]).
test(pfq) :- proves("⊢ x : PFQ → Q ∨ PQ ∨ FQ", [system(kl)]).
test(fpq) :- proves("⊢ x : FPQ → Q ∨ PQ ∨ FQ", [system(kl)]).
test(always) :- proves("x : HQ, x : GQ, x : Q ⊢ x : GHQ", [system(kl)]).
test(lin_tree) :- closes("⊢ x : PFQ → Q ∨ PQ ∨ FQ", kl).

:- end_tests(linear).
