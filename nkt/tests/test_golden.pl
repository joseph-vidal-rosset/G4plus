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
             format('wrote ~w~n', [F]) )).

:- begin_tests(golden).

test(golden, [forall(golden_case(N, S, O)), true(T == G)]) :-
    golden_file(N, F),
    read_file_to_string(F, G0, [encoding(utf8)]),
    string_to_atom(G0, G),
    case_latex(S, O, T).

:- end_tests(golden).
