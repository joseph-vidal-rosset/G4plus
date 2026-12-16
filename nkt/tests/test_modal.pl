:- encoding(utf8).
% The modal language (nkm/2) on the core of nkt: labeled natural deduction
% for modal logics in the style of Simpson (1994) and Viganò (2000), with
% □ as G and ◇ as F, and the relational rules refl, sym, eucl, ser (D) and
% trans< (4). Each characteristic axiom is derived in its system, with a
% proof accepted by the checker, and refuted, by a checked countermodel, in
% a system without the condition it needs.

:- use_module(library(plunit)).
:- ensure_loaded(helpers).

m_proves(S, Sys) :- nkt:with_lang(modal, proves(S, Sys)).
m_refuted(S, Sys) :- nkt:with_lang(modal, ( norm(Sys, _), nkt:normalize_opts(Sys, _, F), refuted(S, F) )).
m_closes(S, Sys) :- nkt:with_lang(modal, ( nkt:normalize_opts(Sys, _, F), closes(S, F) )).

:- prolog_load_context(directory, D),
   atom_concat(D, '/../../composer/modal.html', F),
   assertz(modal_page(F)).

:- begin_tests(modal).

% K and the duality of □ and ◇
test(k) :- m_proves("□(p → q) → (□p → □q)", k).
test(dual_1) :- m_proves("□p → ¬◇¬p", k).
test(dual_2) :- m_proves("¬◇¬p → □p", k).
test(dual_3) :- m_proves("◇p → ¬□¬p", k).
test(nec_distr) :- m_proves("□(p ∧ q) → □p ∧ □q", k).
test(dia_distr) :- m_proves("◇(p ∨ q) → ◇p ∨ ◇q", k).
test(not_box_or) :- m_refuted("□(p ∨ q) → □p ∨ □q", k).

% the characteristic axioms, each in its system and refuted without it
test(t) :- m_proves("□p → p", t).
test(t_not_k) :- m_refuted("□p → p", k).
test(d) :- m_proves("□p → ◇p", d).
test(d_not_k) :- m_refuted("□p → ◇p", k).
test(d_from_t) :- m_proves("□p → ◇p", t).
test(b) :- m_proves("p → □◇p", b).
test(b_not_t) :- m_refuted("p → □◇p", t).
test(four) :- m_proves("□p → □□p", k4).
test(four_s4) :- m_proves("□p → □□p", s4).
test(four_not_t) :- m_refuted("□p → □□p", t).
test(five) :- m_proves("◇p → □◇p", k5).
test(five_s5) :- m_proves("◇p → □◇p", s5).
test(five_not_s4) :- m_refuted("◇p → □◇p", s4).
test(kd45_d) :- m_proves("□p → ◇p", kd45).
test(kd45_4) :- m_proves("□p → □□p", kd45).
test(kd45_not_t) :- m_refuted("□p → p", kd45).
test(s5_b) :- m_proves("p → □◇p", s5).
test(s5_dia_box) :- m_proves("◇□p → □p", s5).
test(s4_not_dia_box) :- m_refuted("◇□p → □p", s4).

% syntax: ASCII, labels, relational premisses, sequents
test(ascii) :- m_proves("[](p => q) => ([]p => []q)", k).
test(labeled) :- m_proves("w : □p, w R v ⊢ v : p", k).
test(premiss) :- m_proves("□p ⊢ ◇p", d).
test(conditions_as_options) :- m_proves("□p → □□p", [refl, trans]).
test(atoms_with_capitals, [true(F == imp(g(at('P')), at('P')))]) :-
    nkt:with_lang(modal, nkt_parse("□P → P", [], lf(w, F))).

% the display tree agrees with the countermodel search
test(trees_agree, [forall(modal_case(S, Sys))]) :-
    nkt:with_lang(modal, (
        nkt:normalize_opts(Sys, _, F),
        nkt_parse(S, Ps, C),
        nkt_countermodel(Ps, C, F, 7, R),
        nkt_tree(Ps, C, F, 7, T),
        (   R = countermodel(_) -> nkt:tr_has_open(T) ; \+ nkt:tr_has_open(T) ) )).

modal_case("□p → p", t).
modal_case("□p → p", k).
modal_case("□p → □□p", s4).
modal_case("◇p → □◇p", s4).
modal_case("◇p → □◇p", s5).
modal_case("p → □◇p", b).
modal_case("□p → ◇p", d).

% the Fitch presentation (strict subproofs, Fitch 1952): the rewritten
% derivation is accepted by the checker, and has Fitch's shape
strict_ok(S, Sys) :-
    nkt:with_lang(modal, (
        nkt:normalize_opts(Sys, O, _), nkt_parse(S, Ps, C),
        nkt_prove(Ps, C, O, P), nkt:strict_proof(P, P1), nkt_check(P1, Ps, O) )).
strict_rules(S, Sys, Rs) :-
    nkt:with_lang(modal, (
        nkt:normalize_opts(Sys, O, _), nkt_parse(S, Ps, C),
        nkt_prove(Ps, C, O, P), nkt_fitch_lines(Ps, P, Ls),
        findall(R, member(fl(_, _, _, _, _, j(R, _)), Ls), Rs) )).

test(strict_checked, [forall(strict_case(S, Sys))]) :- strict_ok(S, Sys).
strict_case("□(p → q) → (□p → □q)", k).
strict_case("□p → p", t).
strict_case("□p → ◇p", d).
strict_case("p → □◇p", b).
strict_case("□p → □□p", k4).
strict_case("□p → □□p", s4).
strict_case("◇p → □◇p", s5).
strict_case("◇p → □◇p", k5).
strict_case("◇□p → □p", s5).
strict_case("□p → □□p", kd45).
strict_case("□(p ∧ q) → □p ∧ □q", k).
strict_case("◇(p ∨ q) → ◇p ∨ ◇q", k).
strict_case("□p → ¬◇¬p", k).
strict_case("□(a → b) → ◇a → ◇b", k).
strict_case("◇(p ∨ q) → ◇p ∨ ◇q", t).

test(fitch_11_8, [true(Rs == [box4, gI(s), impI])]) :- strict_rules("□p → □□p", s4, Rs).
test(fitch_11_12, [true(Rs == [reitK, reitK, impE, gI(s), impI, impI])]) :-
    strict_rules("□(p → q) → (□p → □q)", k, Rs).
test(nec_elim, [true(Rs == [boxT, impI])]) :- strict_rules("□p → p", t, Rs).
test(pos_elim, [true(Rs == [reitK, impE, posE(s), impI, impI])]) :-
    strict_rules("□(a → b) → ◇a → ◇b", k, Rs).
test(labelled_option) :-
    with_output_to(string(Out), nkm("□p → □□p", [s4, output(text), latex(false), fitch(labelled), tree(false)])),
    once(sub_string(Out, _, _, _, "trans")), \+ sub_string(Out, _, _, _, "R4").

% LaTeX: □ in the margin of the strict subproof (Klüwer's \fitchmodalh),
% the world alone in the flag
test(fitchmodalh) :-
    with_output_to(string(Out), nkm("□p → □□p", [s4, tree(false)])),
    once(sub_string(Out, _, _, _, "\\fa \\fa \\fitchmodalh{\\Box} \\boxed{s}\\, ")).

% LaTeX rule names of the strict presentation survive the removal of $
% by the renderer of SWI-Tinker (\Diamond E, not \DiamondE)
test(rule_names_spaced) :-
    forall(member(R, [boxT, diaT, posE(s)]),
           ( nkt:with_lang(modal, nkt:fitch_rule(latex, R, N)),
             atomic_list_concat(Ps, '$', N), atomic_list_concat(Ps, N1),
             \+ sub_atom(N1, _, _, _, 'BoxE'), \+ sub_atom(N1, _, _, _, 'DiamondE'),
             \+ sub_atom(N1, _, _, _, 'DiamondI') )).

% A ↔ B: (A → B) ∧ (B → A) inside a formula; a principal biconditional is
% proved in its two directions, as in G4+
test(iff_inside, [true(C == lf(w, imp(g(and(imp(at(p), at(q)), imp(at(q), at(p)))),
                                     and(imp(g(at(p)), g(at(q))), imp(g(at(q)), g(at(p)))))))]) :-
    nkt:with_lang(modal, nkt_parse("[](p <=> q) => ([]p <=> []q)", [], C)).
test(iff_directions, [true(Cs == [lf(w, imp(g(at(p)), imp(f(imp(at(p), bot)), bot))),
                                  lf(w, imp(imp(f(imp(at(p), bot)), bot), g(at(p))))])]) :-
    nkt:with_lang(modal, nkt:nkt_parse_dirs("□p ↔ ¬◇¬p", [], Cs)).
test(iff_both_proved) :-
    with_output_to(string(Out), nkm("□p ↔ ¬◇¬p", [k, tree(false), fitch(false)])),
    once(sub_string(Out, _, _, _, "biconditional: each direction")),
    once(sub_string(Out, _, _, _, "--- Intuitionistic logic ---")),
    once(sub_string(Out, _, _, _, "--- Classical logic ---")).
% LaTeX output grouped by style (as G4+), so that SWI-Tinker renders both
% directions in each section: both natural deductions after both G4m proofs
test(iff_grouped_by_style) :-
    with_output_to(string(Out), nkm("□p ↔ ¬◇¬p", [k])),
    once(sub_string(Out, B1, _, _, "--- Natural Deduction (tree style) ---")),
    once(sub_string(Out, B2, _, _, "--- Natural Deduction (flag style) ---")), B1 < B2,
    aggregate_all(count, ( sub_string(Out, B, _, _, "--- Sequent Calculus Proof ---"), B < B1 ), 2),
    aggregate_all(count, ( sub_string(Out, B, _, _, "\\begin{prooftree}"), B > B1, B < B2 ), 2),
    aggregate_all(count, ( sub_string(Out, B, _, _, "\\begin{fitch}"), B > B2 ), 2).
test(iff_temporal) :-
    with_output_to(string(Out), nkt("⊢ x : GQ ↔ ¬F¬Q", [kt, tree(false), fitch(false)])),
    aggregate_all(count, sub_string(Out, _, _, _, "Proof found and checked"), 2).

% the temporal language is unchanged after a modal query
test(back_to_temporal) :-
    with_output_to(string(_), nkm("□p → p", t)),
    proves("⊢ x : GQ → GGQ", [trans]).

% the modal query builder (composer/modal.html) offers only known options
test(modal_page_options) :-
    modal_page(F),
    read_file_to_string(F, S, [encoding(utf8)]),
    atomic_list_concat(Parts, 'value="', S), Parts = [_|Rest],
    findall(V, ( member(P, Rest), once(sub_atom(P, Bf, _, _, '"')), sub_atom(P, 0, Bf, _, V),
                 V \== '', \+ sub_atom(V, _, _, _, ' ') ), Vs0),
    sort(Vs0, Vs), Vs \== [],
    % auto: the weakest system, prove/1 of the SWI-Tinker demo (no option)
    forall(( member(V, Vs), V \== auto ), nkt:with_lang(modal, nkt:normalize_opts([V], _, _))).

% prove/1 of the SWI-Tinker demo: the weakest modal systems
test(weakest_t, [nondet]) :-
    with_output_to(string(Out), nkm_weakest("□p → p")),
    sub_string(Out, _, _, _, "Weakest system(s) in which it is valid: T.").
test(weakest_b_s5, [nondet]) :-
    with_output_to(string(Out), nkm_weakest("p → □◇p")),
    sub_string(Out, _, _, _, "Weakest system(s) in which it is valid: B."),
    sub_string(Out, _, _, _, "Countermodels in S4").
test(weakest_k, [nondet]) :-
    with_output_to(string(Out), nkm_weakest("□(p → q) → (□p → □q)")),
    sub_string(Out, _, _, _, "Weakest system(s) in which it is valid: K.").

% prove/1 of the SWI-Tinker demo: the language is read from the text, or
% from the system
test(tinker_prove_modal, [nondet]) :-
    with_output_to(string(Out), nkt_tinker_prove("□p → p")),
    sub_string(Out, _, _, _, "Weakest system(s) in which it is valid: T.").
test(tinker_prove_tense, [nondet]) :-
    with_output_to(string(Out), nkt_tinker_prove("⊢ b : FFQ → FQ")),
    sub_string(Out, _, _, _, "Weakest system(s) in which it is valid: K4t.").
test(tinker_prove_relation) :-
    nkt:modal_text("w : □p, w R v ⊢ v : p"), nkt:modal_text("w R v ⊢ v : p"),
    \+ nkt:modal_text("b : FQ, d < b ⊢ b : PQ"),
    \+ nkt:modal_text("b : FQ, b : FR |- b : F(Q & R)").
test(tinker_prove_system, [nondet]) :-
    with_output_to(string(O1), nkt_tinker_prove(s4:"□p → □□p")),
    sub_string(O1, _, _, _, "(S4)"),
    with_output_to(string(O2), nkt_tinker_prove([kl, dens]:"⊢ b : FQ → FFQ")),
    sub_string(O2, _, _, _, "N(Kl)").

:- end_tests(modal).
