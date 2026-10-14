:- encoding(utf8).
% Golden files: the bussproofs code of the proofs cited on the blog must
% not change silently. After a deliberate change: make golden, then
% check the diff with git before committing.

:- use_module(library(plunit)).
:- ensure_loaded(helpers).

% golden_case(Name, Sequent, Options)
golden_case(a9_consistency,  "x : ¬P(Q ∧ FQ) ⊢ x : ¬(PQ ∧ FQ)", [trans]).
golden_case(a5_mctaggart,    "b : ¬(PQ ∧ FQ), d < b, b < c ⊢ b : ¬Q", [tl]).
golden_case(a9_fuller,       "b : ¬P(Q ∧ FQ), d < b, b < c ⊢ b : ¬Q",
            [trans, tl, lemma("b : ¬(PQ ∧ FQ)")]).
golden_case(gp,              "⊢ x : Q → GPQ", []).
golden_case(four_g,          "⊢ x : GQ → GGQ", [trans]).

% golden countermodel trees (text)
golden_tree(a6_tree_kl, "b : ¬(PQ ∧ FQ), d < b, b < c ⊢ b : ¬Q", kl).
golden_tree(a9_tree_trans, "x : ¬P(Q ∧ FQ) ⊢ x : ¬(PQ ∧ FQ)", trans).

% golden Fitch proofs (LaTeX, fitch.sty by J. W. Klüwer)
golden_fitch(a9_consistency_fitch, "x : ¬P(Q ∧ FQ) ⊢ x : ¬(PQ ∧ FQ)", [trans]).
golden_fitch(a5_mctaggart_fitch, "b : ¬(PQ ∧ FQ), d < b, b < c ⊢ b : ¬Q", [tl]).
golden_fitch(four_g_fitch, "⊢ x : GQ → GGQ", [trans]).

fitch_tex(S, O, T) :-
    norm(O, O1), nkt_parse(S, Ps, C), nkt_prove(Ps, C, O1, P),
    nkt_fitch_latex_string(Ps, P, T0), atom_string(T, T0).

tree_text(S, F, T) :-
    nkt_parse(S, Ps, C), nkt_tree(Ps, C, F, 7, Tr),
    with_output_to(string(T0), nkt_tree_text(Tr)), atom_string(T, T0).

golden_file(Name, File) :-
    source_file(golden_case(_, _, _), Src),
    file_directory_name(Src, Dir),
    format(atom(File), '~w/golden/~w.tex', [Dir, Name]).

% regenerate all golden files (make golden)
write_golden :-
    forall(golden_case(N, S, O),
           ( case_latex(S, O, T), golden_file(N, F),
             setup_call_cleanup(open(F, write, St, [encoding(utf8)]),
                                write(St, T), close(St)),
             format('wrote ~w~n', [F]) )),
    forall(golden_tree(N, S, Fr),
           ( tree_text(S, Fr, T), golden_file(N, F0),
             file_name_extension(B, _, F0), file_name_extension(B, txt, F),
             setup_call_cleanup(open(F, write, St, [encoding(utf8)]),
                                write(St, T), close(St)),
             format('wrote ~w~n', [F]) )),
    forall(golden_fitch(N, S, O),
           ( fitch_tex(S, O, T), golden_file(N, F),
             setup_call_cleanup(open(F, write, St, [encoding(utf8)]),
                                write(St, T), close(St)),
             format('wrote ~w~n', [F]) )).

:- begin_tests(golden).

test(golden, [forall(golden_case(N, S, O)), true(T == G)]) :-
    golden_file(N, F),
    read_file_to_string(F, G0, [encoding(utf8)]),
    string_to_atom(G0, G),
    case_latex(S, O, T).

test(golden_tree, [forall(golden_tree(N, S, Fr)), true(T == G)]) :-
    golden_file(N, F0), file_name_extension(B, _, F0), file_name_extension(B, txt, F),
    read_file_to_string(F, G0, [encoding(utf8)]), atom_string(G, G0),
    tree_text(S, Fr, T).

test(golden_fitch, [forall(golden_fitch(N, S, O)), true(T == G)]) :-
    golden_file(N, F),
    read_file_to_string(F, G0, [encoding(utf8)]), atom_string(G, G0),
    fitch_tex(S, O, T).

:- end_tests(golden).
