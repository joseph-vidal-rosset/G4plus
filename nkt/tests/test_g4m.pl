:- encoding(utf8).
% G4m (g4m/g4m.pl): G4+ for modal logic, a labelled G4 sequent calculus
% (doc/g4-modal-design.org). Its verdicts agree with nkm's (proof <->
% proof, countermodel <-> no proof); every proof passes G4m's own
% checker; the weakest logic is the expected one; nkm shows the G4m proof
% between the countermodel tree and the natural deduction.

:- use_module(library(plunit)).
:- ensure_loaded(helpers).
:- prolog_load_context(directory, D),
   atom_concat(D, '/../../g4m/g4m.pl', F),
   use_module(F).

g4m_level(S, Sys, L) :-
    g4m_parse(S, Ps, G), g4m_prove(Ps, G, [system(Sys)], L, P), g4m_check(P, Sys).
g4m_none(S, Sys) :-
    g4m_parse(S, Ps, G), \+ g4m_prove(Ps, G, [system(Sys)], _, _).

:- begin_tests(g4m).

% the weakest logic
test(k_minimal, [true(L == minimal)]) :- g4m_level("□(p → q) → (□p → □q)", k, L).
test(dual_int, [true(L == intuitionistic)]) :- g4m_level("□p → ¬◇¬p", k, L).
test(dual_classical, [true(L == classical)]) :- g4m_level("¬◇¬p → □p", k, L).
test(dia_bot, [true(L == intuitionistic)]) :- g4m_level("◇⊥ → ⊥", k, L).
test(lem, [true(L == classical)]) :- g4m_level("p ∨ ¬p", k, L).
test(not_not_lem, [true(L == minimal)]) :- g4m_level("¬¬(p ∨ ¬p)", k, L).
test(ik_dia_or, [true(L == minimal)]) :- g4m_level("◇(p ∨ q) → ◇p ∨ ◇q", k, L).

% characteristic axioms: minimal in their system, unproved without it
test(axioms, [forall(member(S-Sys, ["□p → p"-t, "□p → ◇p"-d, "p → □◇p"-b, "□p → □□p"-k4,
                                    "□p → □□p"-s4, "◇p → □◇p"-k5, "◇p → □◇p"-s5,
                                    "◇□p → □p"-s5, "□p → ◇p"-kd45])),
               true(L == minimal)]) :- g4m_level(S, Sys, L).
test(non_theorems, [forall(member(S-Sys, ["□p → p"-k, "□p → ◇p"-k, "p → □◇p"-t,
                                          "□p → □□p"-t, "◇p → □◇p"-s4,
                                          "□(p ∨ q) → □p ∨ □q"-k]))]) :- g4m_none(S, Sys).

% G4m and nkm agree
test(agree, [forall(agree_case(S, Sys))]) :-
    nkt:with_lang(modal, ( nkt:normalize_opts(Sys, O, F), nkt_parse(S, Ps, C),
                           nkt_countermodel(Ps, C, F, 7, CM) )),
    g4m_parse(S, GP, GG),
    (   CM = countermodel(_)
    ->  \+ g4m_prove(GP, GG, [system(Sys)], _, _)
    ;   nkt:with_lang(modal, nkt_prove(Ps, C, O, _)),
        g4m_prove(GP, GG, [system(Sys)], _, P), g4m_check(P, Sys)
    ).
agree_case("□p ∧ ◇q → ◇(p ∧ q)", k).
agree_case("◇p ∨ ◇q → ◇(p ∨ q)", k).
agree_case("◇◇p → ◇p", k4).
agree_case("□◇□◇p → □◇p", s4).
agree_case("◇□p → p", b).
agree_case("□(◇p → □◇p)", s5).
agree_case("◇□p → □◇p", s4).
agree_case("◇p ∧ ◇q → ◇(p ∧ q)", s5).
agree_case("w : □p, w R v ⊢ v : p", k).

% the checker rejects a wrong step
test(checker_rejects) :-
    g4m_parse("□p → □□p", Ps, G), g4m_prove(Ps, G, [system(s4)], _, n(_, S, Sub)),
    \+ with_output_to(string(_), g4m_check(n(andR, S, Sub), s4)),      % wrong rule
    g4m_parse("□p → □□p", Ps2, G2), g4m_prove(Ps2, G2, [system(s4)], _, P2),
    \+ with_output_to(string(_), g4m_check(P2, k)).                   % wrong frame

% a relation taken from the closure is shown with its frame conditions
test(closure_shown) :-
    g4m_parse("□p → □□p", Ps, G),
    with_output_to(string(Out), g4m:g4m_section(Ps, G, s4, text, _)),
    once(sub_string(Out, _, _, _, "L□ (trans)")).
test(closure_shown_latex) :-
    g4m_parse("◇p → □◇p", Ps, G),
    with_output_to(string(Out), g4m:g4m_section(Ps, G, s5, latex, _)),
    once(sub_string(Out, _, _, _, "R\\Diamond_{\\mathrm{sym, trans}}")).

% a principal biconditional: two directions, each with its own logic
test(iff_directions, [true(Ls == [intuitionistic, classical])]) :-
    g4m_parse_dirs("□p <=> ¬◇¬p", Ps, Gs),
    findall(L, ( member(G, Gs), g4m_prove(Ps, G, [system(k)], L, _) ), Ls).

% nkm shows the G4m proof (in G4+'s layout), unless sequent(false)
test(nkm_shows_g4m) :-
    with_output_to(string(Out), nkm("□p → □□p", [s4, tree(false)])),
    once(sub_string(Out, _, _, _, "--- Sequent Calculus Proof ---")),
    once(sub_string(Out, _, _, _, "--- Minimal logic ---")).
test(nkm_sequent_false) :-
    with_output_to(string(Out), nkm("□p → □□p", [s4, tree(false), sequent(false)])),
    \+ sub_string(Out, _, _, _, "Sequent Calculus").

:- end_tests(g4m).
