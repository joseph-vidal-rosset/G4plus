%%% tableau_v6.pl -- Lean Analytic Tableau Prover with Countermodels
%%%
%%% Architecture: tab_(Pos, Neg, Queue, Proof)
%%%   Pos   = list of positive atoms on the branch
%%%   Neg   = list of negated atoms on the branch
%%%   Queue = list of complex formulas to process
%%%
%%% For countermodels: open_tab_(Pos, Neg, Queue, Model)
%%%   succeeds when a branch stays open, returning the model.
%%% prop_tableau.pl — Lean Propositional Tableau Prover
% :- module(prop_tableau, [prove/1]).

:- use_module(library(lists)).
:- use_module(library(statistics)).

:- (getenv('TPTP', _) -> true ; setenv('TPTP', '/home/joseph/src/TPTP-v9.2.1')).

:- op( 500, fy, ~).
:- op(1000, xfy, &).
:- op(1100, xfy, '|').
:- op(1110, xfy, =>).
:- op(1120, xfx, <=>).

%%% ===============================================================
%%% PART 1: Tableau for proof search (closes all branches)
%%% ===============================================================

%%% Queue empty: branch is open (failure = cannot close)
tab_(_, _, [], _) :- !, fail.

%%% Double negation
tab_(Pos, Neg, [~ ~X | Rest], Proof) :- !,
        tab_(Pos, Neg, [X | Rest], Proof).

%%% Alpha: conjunction
tab_(Pos, Neg, [X & Y | Rest], Proof) :- !,
        tab_(Pos, Neg, [X, Y | Rest], Proof).

%%% Alpha: negated disjunction
tab_(Pos, Neg, [~(X '|' Y) | Rest], Proof) :- !,
        tab_(Pos, Neg, [~X, ~Y | Rest], Proof).

%%% Alpha: negated conditional
tab_(Pos, Neg, [~(X => Y) | Rest], Proof) :- !,
        tab_(Pos, Neg, [X, ~Y | Rest], Proof).

%%% Biconditional (native Smullyan rule)
tab_(Pos, Neg, [X <=> Y | Rest], Proof) :- !,
        tab_(Pos, Neg, [X, Y | Rest], PL),
        tab_(Pos, Neg, [~X, ~Y | Rest], PR),
        Proof = bic(X <=> Y, PL, PR).

%%% Negated biconditional
tab_(Pos, Neg, [~(X <=> Y) | Rest], Proof) :- !,
        tab_(Pos, Neg, [X, ~Y | Rest], PL),
        tab_(Pos, Neg, [~X, Y | Rest], PR),
        Proof = bic(~(X <=> Y), PL, PR).

%%% Beta: negated conjunction
tab_(Pos, Neg, [~(X & Y) | Rest], Proof) :- !,
        tab_(Pos, Neg, [~X | Rest], PL),
        tab_(Pos, Neg, [~Y | Rest], PR),
        Proof = beta(~(X & Y), PL, PR).

%%% Beta: disjunction
tab_(Pos, Neg, [(X '|' Y) | Rest], Proof) :- !,
        tab_(Pos, Neg, [X | Rest], PL),
        tab_(Pos, Neg, [Y | Rest], PR),
        Proof = beta(X '|' Y, PL, PR).

%%% Beta: conditional
tab_(Pos, Neg, [(X => Y) | Rest], Proof) :- !,
        tab_(Pos, Neg, [~X | Rest], PL),
        tab_(Pos, Neg, [Y | Rest], PR),
        Proof = beta(X => Y, PL, PR).

%%% Positive literal: check contradiction or store
tab_(Pos, Neg, [A | Rest], Proof) :-
        is_atomic_fml(A), !,
        (   memberchk(A, Neg)
        ->  Proof = closed(A)
        ;   tab_([A | Pos], Neg, Rest, Proof)
        ).

%%% Negative literal: check contradiction or store
tab_(Pos, Neg, [~A | Rest], Proof) :-
        is_atomic_fml(A), !,
        (   memberchk(A, Pos)
        ->  Proof = closed(A)
        ;   tab_(Pos, [A | Neg], Rest, Proof)
        ).

%%% Atomic formula test: not a connective.
%%% Uses functor/3 (O(1) builtin) to check the principal functor.
is_atomic_fml(X) :- atomic(X), !.
is_atomic_fml(X) :-
        compound(X),
        functor(X, F, _),
        F \== (~), F \== (&), F \== ('|'),
        F \== (=>), F \== (<=>), F \== (=).

%%% ===============================================================
%%% PART 2: Open branch search (for countermodels)
%%%
%%% open_tab_(Pos, Neg, Queue, Model)
%%% Succeeds if SOME branch of the tableau stays open.
%%% Model = model(TrueAtoms, FalseAtoms)
%%% ===============================================================

%%% Queue empty: branch is open! Return the model.
open_tab_(Pos, Neg, [], model(Pos, Neg)) :- !.

%%% Double negation
open_tab_(Pos, Neg, [~ ~X | Rest], Model) :- !,
        open_tab_(Pos, Neg, [X | Rest], Model).

%%% Alpha: conjunction -- both components on same branch
open_tab_(Pos, Neg, [X & Y | Rest], Model) :- !,
        open_tab_(Pos, Neg, [X, Y | Rest], Model).

%%% Alpha: negated disjunction
open_tab_(Pos, Neg, [~(X '|' Y) | Rest], Model) :- !,
        open_tab_(Pos, Neg, [~X, ~Y | Rest], Model).

%%% Alpha: negated conditional
open_tab_(Pos, Neg, [~(X => Y) | Rest], Model) :- !,
        open_tab_(Pos, Neg, [X, ~Y | Rest], Model).

%%% Biconditional: SOME branch must stay open
open_tab_(Pos, Neg, [X <=> Y | Rest], Model) :- !,
        (   open_tab_(Pos, Neg, [X, Y | Rest], Model)
        ;   open_tab_(Pos, Neg, [~X, ~Y | Rest], Model)
        ).

%%% Negated biconditional: SOME branch must stay open
open_tab_(Pos, Neg, [~(X <=> Y) | Rest], Model) :- !,
        (   open_tab_(Pos, Neg, [X, ~Y | Rest], Model)
        ;   open_tab_(Pos, Neg, [~X, Y | Rest], Model)
        ).

%%% Beta: negated conjunction -- SOME branch must stay open
open_tab_(Pos, Neg, [~(X & Y) | Rest], Model) :- !,
        (   open_tab_(Pos, Neg, [~X | Rest], Model)
        ;   open_tab_(Pos, Neg, [~Y | Rest], Model)
        ).

%%% Beta: disjunction -- SOME branch must stay open
open_tab_(Pos, Neg, [(X '|' Y) | Rest], Model) :- !,
        (   open_tab_(Pos, Neg, [X | Rest], Model)
        ;   open_tab_(Pos, Neg, [Y | Rest], Model)
        ).

%%% Beta: conditional -- SOME branch must stay open
open_tab_(Pos, Neg, [(X => Y) | Rest], Model) :- !,
        (   open_tab_(Pos, Neg, [~X | Rest], Model)
        ;   open_tab_(Pos, Neg, [Y | Rest], Model)
        ).

%%% Positive literal: contradiction closes branch, otherwise store
open_tab_(Pos, Neg, [A | Rest], Model) :-
        is_atomic_fml(A), !,
        \+ memberchk(A, Neg),
        (   memberchk(A, Pos)
        ->  open_tab_(Pos, Neg, Rest, Model)
        ;   open_tab_([A | Pos], Neg, Rest, Model)
        ).

%%% Negative literal: contradiction closes branch, otherwise store
open_tab_(Pos, Neg, [~A | Rest], Model) :-
        is_atomic_fml(A), !,
        \+ memberchk(A, Pos),
        (   memberchk(A, Neg)
        ->  open_tab_(Pos, Neg, Rest, Model)
        ;   open_tab_(Pos, [A | Neg], Rest, Model)
        ).

%%% ===============================================================
%%% PART 3: Public interface
%%% ===============================================================

tab(Queue, Proof) :-
        tab_([], [], Queue, Proof).

provable(Formula, Proof) :-
        tab([~ Formula], Proof).

countermodel(Formula, Model) :-
        open_tab_([], [], [~ Formula], Model).

%%% ---------------------------------------------------------------
%%% prove/1 -- unified driver: proves or gives countermodel
%%% ---------------------------------------------------------------

prove(Formula) :-
        (   time(tab([~ Formula], Proof))
        ->  nl, write('VALID. Proof term:'), nl, nl,
            write('    '), portray_clause(Proof), nl,
            write('Q.E.D.'), nl, nl
        ;   nl, write('NOT VALID.'), nl,
            (   countermodel(Formula, model(Pos, Neg))
            ->  write('Countermodel:'), nl,
                format_model(Pos, Neg)
            ;   write('(no countermodel found)'), nl
            ),
            nl
        ).

%%% ---------------------------------------------------------------
%%% Pretty-print countermodel
%%% ---------------------------------------------------------------

format_model(Pos, Neg) :-
        sort(Pos, SP), sort(Neg, SN),
        (   SP \= []
        ->  forall(member(A, SP),
                   (write('    '), write(A), write(' = true'), nl))
        ;   true
        ),
        (   SN \= []
        ->  forall(member(A, SN),
                   (write('    '), write(A), write(' = false'), nl))
        ;   true
        ).

write_atoms([], _) :- !.
write_atoms([A], _) :- !, write(A).
write_atoms([A|R], All) :- write(A), write(', '), write_atoms(R, All).

%%% ===============================================================
%%% PART 4: Tests
%%% ===============================================================

test :-
    write('=== Valid formulas ==='), nl,
    Fs = [
        ( (p => q) <=> (~ q => ~ p) ),
        ( ~ ~ p <=> p ),
        ( ~ (p => q) => (q => p) ),
        ( (~ p => q) <=> (~ q => p) ),
        ( ((p '|' q) => (p '|' r)) => (p '|' (q => r)) ),
        ( p '|' ~ p ),
        ( (p & (p => q)) => q ),
        ( ~(p & q) <=> (~p '|' ~q) ),
        ( ((p => q) => p) => p ),
        ( ((p <=> q) <=> r) <=> (p <=> (q <=> r)) )
    ],
    test_valid(Fs, 1),

    write('=== Non-tautologies with countermodels ==='), nl,
    Inv = [
        (p => q),
        (p '|' q),
        (p & q),
        (p <=> q),
        ((p '|' q) => p),
        ((p => q) => q),
        (~p => p),
        ((p => q) => (~p => ~q)),    % converse error
        ((p '|' q) => (p & q)),       % disjunction doesn't imply conjunction
        ((p => q) & (r => s)) => ((p '|' r) => (q & s))  % subtle
    ],
    test_counter(Inv, 1).

test_valid([], _).
test_valid([F|R], N) :-
    format('  ~w: ', [N]),
    (provable(F, _) -> write('VALID') ; write('NOT VALID -- BUG!')),
    nl, N1 is N+1, test_valid(R, N1).

test_counter([], _).
test_counter([F|R], N) :-
    format('  ~w: ~w~n', [N, F]),
    (   provable(F, _)
    ->  write('    BUG: reported valid!'), nl
    ;   (   countermodel(F, model(Pos, Neg))
        ->  sort(Pos, SP), sort(Neg, SN),
            format('    True: ~w  False: ~w~n', [SP, SN]),
            %% Verify the countermodel
            (   verify_model(F, SP, SN)
            ->  write('    [verified]'), nl
            ;   write('    [VERIFICATION FAILED]'), nl
            )
        ;   write('    no countermodel found -- BUG!'), nl
        )
    ),
    N1 is N+1, test_counter(R, N1).

%%% ---------------------------------------------------------------
%%% Verify countermodel: evaluate formula under the assignment
%%% ---------------------------------------------------------------

eval(A, Pos, _) :- atomic(A), !, memberchk(A, Pos).
eval(~A, Pos, Neg) :- !, \+ eval(A, Pos, Neg).
eval(A & B, Pos, Neg) :- !, eval(A, Pos, Neg), eval(B, Pos, Neg).
eval(A '|' B, Pos, Neg) :- !, (eval(A, Pos, Neg) ; eval(B, Pos, Neg)).
eval(A => B, Pos, Neg) :- !, (\+ eval(A, Pos, Neg) ; eval(B, Pos, Neg)).
eval(A <=> B, Pos, Neg) :- !,
        (   eval(A, Pos, Neg)
        ->  eval(B, Pos, Neg)
        ;   \+ eval(B, Pos, Neg)
        ).

verify_model(F, Pos, Neg) :-
        \+ eval(F, Pos, Neg).

%%% ---------------------------------------------------------------
%%% Benchmarks
%%% ---------------------------------------------------------------

bench_bic_assoc :-
    write('Bic assoc:  '),
    time(provable(((p <=> q) <=> r) <=> (p <=> (q <=> r)), _)), nl.
bench_peirce :-
    write('Peirce:     '),
    time(provable(((p => q) => p) => p, _)), nl.
bench_demorgan :-
    write('De Morgan:  '),
    time(provable(~(p & q) <=> (~p '|' ~q), _)), nl.
bench_p1 :-
    write('Pelletier 1: '),
    time(provable((p => q) <=> (~q => ~p), _)), nl.

bench :- bench_bic_assoc, bench_peirce, bench_demorgan, bench_p1.

%%% ===============================================================
%%% PART 5: TPTP FOF Reader
%%% ===============================================================

%%% TPTP operators (must match TPTP syntax)
:- op(1130, xfy, <~>).   % negated biconditional
:- op(1110, xfy, <=).    % reverse implication
:- op(1000, xfy, ~&).    % negated conjunction
:- op(1100, xfy, '~|').  % negated disjunction
:- op( 400, xfx, =).     % equality
:- op( 300, xf, !).      % for != syntax
:- op( 299, fx, $).      % for $true/$false

%%% Read TPTP FOF file -> extract axioms and conjecture
%%% Result: if axioms A1,..,An and conjecture C, prove (A1 & ... & An) => C
%%% If no conjecture (CNF-like), prove conjunction of all formulas.

tptp_read(File, Formula) :-
        file_directory_name(File, FileDir),
        open(File, read, Stream),
        read_fof_terms(Stream, FileDir, Axioms, Conjecture),
        close(Stream),
        build_problem(Axioms, Conjecture, Formula).

read_fof_terms(Stream, FileDir, Axioms, Conjecture) :-
        read_fof_terms_(Stream, FileDir, [], none, Axioms, Conjecture).

read_fof_terms_(Stream, FileDir, AxAcc, ConAcc, Axioms, Conjecture) :-
        (   at_end_of_stream(Stream)
        ->  reverse(AxAcc, Axioms), Conjecture = ConAcc
        ;   catch(read_term(Stream, Term, []), _Error, Term = error_skip),
            (   Term = end_of_file
            ->  reverse(AxAcc, Axioms), Conjecture = ConAcc
            ;   Term = error_skip
            ->  read_fof_terms_(Stream, FileDir, AxAcc, ConAcc, Axioms, Conjecture)
            ;   process_fof_term(Term, FileDir, AxAcc, ConAcc, AxAcc1, ConAcc1),
                read_fof_terms_(Stream, FileDir, AxAcc1, ConAcc1, Axioms, Conjecture)
            )
        ).

process_fof_term(fof(_Name, Type, Fml), _FileDir, AxIn, ConIn, AxOut, ConOut) :- !,
        tptp_translate(Fml, F1),
        (   Type = conjecture
        ->  AxOut = AxIn, ConOut = F1
        ;   %% axiom, hypothesis, lemma, definition, assumption -- all axioms
            AxOut = [F1 | AxIn], ConOut = ConIn
        ).
process_fof_term(include(RelPath), FileDir, AxIn, ConIn, AxOut, ConOut) :- !,
        resolve_include_path(RelPath, FileDir, FullPath),
        (   FullPath \= ''
        ->  file_directory_name(FullPath, IncDir),
            open(FullPath, read, IncStream),
            read_fof_terms(IncStream, IncDir, IncAxioms, IncConj),
            close(IncStream),
            append(IncAxioms, AxIn, AxOut),
            (IncConj \= none -> ConOut = IncConj ; ConOut = ConIn)
        ;   %% Include file not found, skip
            AxOut = AxIn, ConOut = ConIn
        ).
process_fof_term(_, _, Ax, Con, Ax, Con).  % skip unknown terms

%%% Resolve include path: try relative to source file, then $TPTP
resolve_include_path(RelPath, FileDir, FullPath) :-
        %% Try relative to source file directory
        atom_concat(FileDir, '/', Prefix1),
        atom_concat(Prefix1, RelPath, AbsPath1),
        (   exists_file(AbsPath1)
        ->  FullPath = AbsPath1
        ;   %% Try relative to $TPTP
            (   getenv('TPTP', TptpPath)
            ->  atom_concat(TptpPath, '/', Prefix2),
                atom_concat(Prefix2, RelPath, AbsPath2),
                (   exists_file(AbsPath2)
                ->  FullPath = AbsPath2
                ;   FullPath = ''
                )
            ;   FullPath = ''
            )
        ).

%%% Translate TPTP formula to our syntax
tptp_translate((A <=> B), (A1 <=> B1)) :- !,
        tptp_translate(A, A1), tptp_translate(B, B1).
tptp_translate((A <~> B), ~(A1 <=> B1)) :- !,
        tptp_translate(A, A1), tptp_translate(B, B1).
tptp_translate((A => B), (A1 => B1)) :- !,
        tptp_translate(A, A1), tptp_translate(B, B1).
tptp_translate((A <= B), (B1 => A1)) :- !,
        tptp_translate(A, A1), tptp_translate(B, B1).
tptp_translate((A '|' B), (A1 '|' B1)) :- !,
        tptp_translate(A, A1), tptp_translate(B, B1).
tptp_translate((A '~|' B), ~(A1 '|' B1)) :- !,
        tptp_translate(A, A1), tptp_translate(B, B1).
tptp_translate((A & B), (A1 & B1)) :- !,
        tptp_translate(A, A1), tptp_translate(B, B1).
tptp_translate((A ~& B), ~(A1 & B1)) :- !,
        tptp_translate(A, A1), tptp_translate(B, B1).
tptp_translate(~A, ~A1) :- !, tptp_translate(A, A1).
tptp_translate($true, (p___tptp_true '|' ~p___tptp_true)) :- !.
tptp_translate($false, (p___tptp_false & ~p___tptp_false)) :- !.
tptp_translate(A, A).  % atoms pass through

%%% Build the formula from axioms + conjecture
build_problem([], none, _) :- !,
        fail.
build_problem([], Conj, Conj) :- !,
        Conj \= none.
build_problem(Axioms, none, Problem) :- !,
        %% No conjecture: unsatisfiability check.
        %% The axioms should be contradictory.
        %% We check if (A1 & ... & An) => $false is provable,
        %% i.e., if the axioms entail a contradiction.
        %% Encoded as: axioms => (p___bot & ~p___bot)
        list_to_conjunction(Axioms, AxConj),
        Problem = (AxConj => (p___bot & ~p___bot)).
build_problem(Axioms, Conj, AxConj => Conj) :-
        Conj \= none,
        list_to_conjunction(Axioms, AxConj).

list_to_conjunction([X], X) :- !.
list_to_conjunction([X|Xs], X & Rest) :-
        list_to_conjunction(Xs, Rest).

%%% ===============================================================
%%% PART 6: TPTP main entry point (for shell script)
%%% ===============================================================

%%% tptp_main(+File, +Timeout)
%%% Called from shell script. Prints SZS status line.
tptp_main(File, Timeout) :-
        (   catch(
                call_with_time_limit(Timeout,
                    tptp_main_(File)),
                time_limit_exceeded,
                (write('% SZS status Timeout'), nl)
            )
        ->  true
        ;   write('% SZS status GaveUp'), nl
        ).

tptp_main_(File) :-
        file_directory_name(File, FileDir),
        open(File, read, Stream),
        read_fof_terms(Stream, FileDir, Axioms, Conjecture),
        close(Stream),
        (   Axioms = [], Conjecture = none
        ->  write('% SZS status Inappropriate'), nl
        ;   build_problem(Axioms, Conjecture, Formula),
            (   contains_equality(Formula)
            ->  write('% SZS status Inappropriate'), nl
            ;   (   provable(Formula, _)
                ->  (   Conjecture = none
                    ->  write('% SZS status Unsatisfiable'), nl
                    ;   write('% SZS status Theorem'), nl
                    )
                ;   (   Conjecture = none
                    ->  write('% SZS status Satisfiable'), nl
                    ;   write('% SZS status CounterSatisfiable'), nl
                    )
                )
            )
        ).

%%% Check if formula contains equality (= operator)
contains_equality(_ = _) :- !.
contains_equality(~A) :- !, contains_equality(A).
contains_equality(A & B) :- !, (contains_equality(A) ; contains_equality(B)).
contains_equality(A '|' B) :- !, (contains_equality(A) ; contains_equality(B)).
contains_equality(A => B) :- !, (contains_equality(A) ; contains_equality(B)).
contains_equality(A <=> B) :- !, (contains_equality(A) ; contains_equality(B)).
