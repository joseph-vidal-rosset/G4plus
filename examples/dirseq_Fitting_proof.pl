% From "leanTaP revisited" by Melvin Fitting
% https://web.archive.org/web/20130619173311/http://citeseerx.ist.psu.edu/viewdoc/download?doi=10.1.1.36.3518&rep=rep1&type=pdf


:- use_module(library(lists)).
:- use_module(library(statistics)).
:- [latex_dirseq]. % latex printer
% operator definitions (TPTP syntax)
/*
:- op( 500, fy, ~).             % negation
:- op(1000, xfy, &).    % conjunction
:- op(1100, xfy, '|').  % disjunction
:- op(1110, xfy, =>).   % conditional
:- op(1120, xfy, <=>).  % biconditional
*/
/*
Next, a classification of formula types,
& instances.
*/
type(~ (~(X)), doub, X, _).
type(~((X & Y)), disj, ~ X, ~ Y).
type((X | Y), disj, X, Y).
type((X => Y), disj, ~ X, Y).    % vacuous discharge
type((~ X | Y), disj, Y, ~ X).
type((X & Y), conj, X, Y).
type(~((X | Y)), conj, ~ X, ~ Y).
type((X <=> Y), conj, (~ X | Y), (X | ~Y)).
type(~((X => Y)), conj, X, ~ Y).
type(~((X <=> Y)), conj, (X | Y), (~X | ~Y)).
/*
type(~ (~(X)), doub, X, _).
type(~((X & Y)), disj, ~ X, ~ Y).
type((X | Y), disj, X, Y).
type((X => Y), disj, Y, ~ X).    % vacuous discharge
type((~ X | Y), disj, Y, ~ X).   % vacuous discharge again
*/
/*
Now the heart of the matter.
thm(Lambda, Gamma) :-
the sequent Lambda --> Gamma is provable.

*/


thm(Lambda > [Doubleneg | Gamma],Proof) :-
        type(Doubleneg, doub, X, _),
        !,
        thm(Lambda > [X | Gamma],Rule_applied),
        Proof = dn(Lambda > [Doubleneg | Gamma], Rule_applied).

thm(Lambda > [Beta | Gamma], Proof) :-
        type(Beta, disj, Beta1, Beta2),
        !,
        thm(Lambda > [Beta1, Beta2 | Gamma], Rule_applied),
        Proof = beta(Lambda > [Beta | Gamma], Rule_applied).

thm(Lambda > [Alpha | Gamma], Proof) :-
        type(Alpha, conj, Alpha1, Alpha2),
        !,
        thm(Lambda > [Alpha1 | Gamma], Rule_applied1),
        !,
        thm(Lambda > [Alpha2 | Gamma], Rule_applied2),
        Proof = alpha(Lambda > [Alpha | Gamma],Rule_applied1, Rule_applied2).

/*
thm([L1|Lambda], [L2|_]) :-
        (
          L1 = L2, !
        ;
          thm(Lambda, [L2])
        ).

thm(Lambda, [~ L | Gamma]) :-
        thm([L | Lambda], Gamma), !.

thm(Lambda, [L | Gamma]) :-
        thm([~ L | Lambda], Gamma), !.
*/

/* Wang McCarthy */
% thm(Lambda, [L|_]) :- member(L, Lambda), !.
/* Wang McCarthy */

/* The three following clauses in this order are inspired by   Wang McCarthy  https://www.softwarepreservation.org/projects/LISP/book/LISP%201.5%20Programmers%20Manual.pdf  page 44 ff */
/*https://stackoverflow.com/questions/73763012/exctraction-of-the-proof-from-fittings-leantap-prolog-prover/73779897#73779897*/

thm(Lambda > [L|Gamma], Proof) :-
        member(L, Lambda),
        !,
        Proof = ax(Lambda > [L|Gamma], ax).

thm(Lambda > [~ L | Gamma], Proof) :- !,
        thm([L | Lambda] > Gamma, Rule_applied),
        Proof = dual(Lambda > [~ L | Gamma], Rule_applied).

thm(Lambda > [L | Gamma], Proof) :-
        thm([~ L | Lambda] >  Gamma, Rule_applied),
        Proof = dual(Lambda > [L | Gamma],Rule_applied).



/*
Finally, the driver.
*/

prove(Formula) :-
        time(thm([] > [Formula], Proof)),
        nl,
        write('Prolog Proof: '),nl,nl,
        write('    '),
        portray_clause(Proof),nl,
        write('Q.E.D.'),
        nl,
        !,
        term_lower_upper(Proof,J),
        nl,
        write('L_Proof: '),nl,nl,
        latex(J,_LaTeX_output),!,
        nl,
        nl.
