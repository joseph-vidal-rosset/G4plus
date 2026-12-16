:- encoding(utf8).
% =========================================================================
% bethtobell.pl -- BethToBell: classical Beth trees, then intuitionistic
%                  Bell trees, for propositional and first-order logic
% =========================================================================
% Code: Claude (Anthropic), written for Joseph Vidal-Rosset, who
% commissioned the program and directed its design (December 2026).
% Method: J. L. Bell, D. DeVidi & G. Solomon, Logical Options (Broadview,
% 2001), sections 1.3, 2.2, 5.2 and 5.3, completed as described below.
% License: GNU General Public License v3, as G4+.
% =========================================================================
% Pipeline (b2b/1, b2b/2):
%   1. Classical refutation tree in the unsigned style of Jeffrey (1967):
%      start from ~F.  An open saturated branch gives a classical
%      countermodel, so F is not an intuitionistic theorem either.
%   2. Otherwise, intuitionistic tree after Bell, DeVidi & Solomon,
%      Logical Options (2001): ?F, transport of asserted formulas across
%      horizontal lines, forks, plus three rules that make the method
%      precise:
%        R1  every world is saturated before its fork (?<=> included);
%        R2  transported asserted formulas are developed again in each
%            new world;
%        R3  economy: ?(A => B) with A asserted in the world gives ?B in
%            place; ?~A with A asserted, and ?![x]:A with some ?A(c)
%            already in the world, are satisfied in place.
%      Propositional case: a decision procedure (R3 bounds the depth).
%      First-order case: ?![x]:A opens a new world with a new constant
%      (growing domains), ![x]:A asserted and ??[x]:A are instantiated
%      with every constant of the world; the search is bounded by a
%      maximum number of constants and of steps.  Verdicts: proved,
%      refuted (finite countermodel), or undetermined.
%   3. Every countermodel is checked by an evaluator that is independent
%      of the trees before it is reported.
%   Strategy (it changes the size of the trees, never the verdicts):
%      closing branchings and closing instances first; universal
%      formulas whose instances need new names last; in a Bell tree, a
%      fork is tried as soon as one of its prongs closes, since a closed
%      prong closes the branch whatever the rest of the world adds.
%   Pruning: if a branch below a branching closes without using any line
%      the branching added to it (nor any line obtained from those), the
%      branching was not needed: it is left out, and the other branch is
%      not developed.  This is what keeps the trees of formulas with many
%      instances (Pelletier 26: 7520 lines without it, 98 with it) small.
%   Loop check (Beth trees): UI is not applied to a name introduced by EI
%      when the instance only repeats a line of the path with that name
%      in place of an older one; the path then stops (marked as a loop),
%      as in a hand-made tree, and its countermodel is read on the names
%      of the path: the atoms asserted on it true, the denied ones false,
%      the others completed by a search; the model is checked, and if no
%      completion falsifies the formula, the path is developed in full.
%   4. Output: plain text report and timings; LaTeX source (qtree).
%
% Input syntax: that of G4+ (i_operators.pl):
%   ~A   A & B   A | B   A => B   A <=> B   #   ![x]:A   ?[x]:A
%   Bound variables are lowercase atoms (x, y, ...), as in G4+; a Prolog
%   variable (X, Y, ...) is a syntax error.  Also all x:A, ex x:A, <~>, <=, ~|, ~&, and the falsum/verum synonyms
%   of G4+ (f, bot, bottom, falsum, $false; t, top, verum, $true).
%   Equality and function symbols are not supported (use prove/1).
% =========================================================================

:- module(bethtobell,
          [ b2b_prove/1,
            b2b/1, b2b/2,
            b2b_all/2, b2b_all/3,
            b2b_help/0, b2b_version/1,
            b2b_parse/2,
            b2b_beth/4, b2b_bell/4,
            b2b_classical_true/2, b2b_forces/2,
            b2b_json/3, b2b_json_text/3, b2b_web/3
          ]).

:- use_module(library(lists)).
:- use_module(library(apply)).
:- use_module(library(yall)).
:- use_module(library(option)).
:- use_module(library(pairs)).

b2b_version('1.5').

% The G4+ operator table, declared in module user so that formulas typed
% at the top level read the same way with or without G4+ (identical to
% the declarations of i_operators.pl).
:- op( 500, fy,  user:(~)).
:- op(1000, xfy, user:(&)).
:- op(1100, xfy, user:('|')).
:- op(1110, xfy, user:(=>)).
:- op(1130, xfy, user:(<=>)).
:- op( 500, xfy, user:(:)).
:- op( 500, fy,  user:(!)).
:- op( 500, fy,  user:(?)).
:- op( 500, fy,  user:(all)).
:- op( 500, fy,  user:(ex)).
:- op(1130, xfy, user:(<~>)).
:- op(1110, xfy, user:(<=)).
:- op(1100, xfy, user:('~|')).
:- op(1000, xfy, user:(~&)).

% =========================================================================
% 1. PARSING: G4+ terms -> internal syntax
% =========================================================================
% Internal formulas:
%   bot | at(Atom) | not(A) | and(A,B) | or(A,B) | imp(A,B) | iff(A,B)
%   | all(Name, Var, Body) | ex(Name, Var, Body)
% Atom is a propositional letter or p(t1,...,tn) with constant arguments
% or bound variables.  Internally, bound variables are Prolog variables
% (the lowercase atoms of the input are replaced when parsing).

b2b_parse(F, I) :-
    catch(parse(F, [], I),
          b2b_error(Msg),
          ( format("BethToBell: ~w~n", [Msg]), fail )).

bottom_name(F) :- memberchk(F, ['#', f, bot, bottom, falsum, '$false']).
top_name(F)    :- memberchk(F, [t, top, verum, '$true']).

parse(F, _, _) :- var(F), !,
    throw(b2b_error('syntax error: a formula cannot be a Prolog variable')).
parse(F, _, bot) :- atom(F), bottom_name(F), !.
parse(F, _, imp(bot, bot)) :- atom(F), top_name(F), !.
parse('~'(A), E, not(IA)) :- !, parse(A, E, IA).
parse('&'(A,B), E, and(IA,IB)) :- !, parse(A, E, IA), parse(B, E, IB).
parse('|'(A,B), E, or(IA,IB)) :- !, parse(A, E, IA), parse(B, E, IB).
parse('=>'(A,B), E, imp(IA,IB)) :- !, parse(A, E, IA), parse(B, E, IB).
parse('<=>'(A,B), E, iff(IA,IB)) :- !, parse(A, E, IA), parse(B, E, IB).
parse('<~>'(A,B), E, not(iff(IA,IB))) :- !, parse(A, E, IA), parse(B, E, IB).
parse('<='(A,B), E, imp(IB,IA)) :- !, parse(A, E, IA), parse(B, E, IB).
parse('~|'(A,B), E, not(or(IA,IB))) :- !, parse(A, E, IA), parse(B, E, IB).
parse('~&'(A,B), E, not(and(IA,IB))) :- !, parse(A, E, IA), parse(B, E, IB).
parse('!'(':'(Vs,A)), E, I) :- !, quant(all, Vs, A, E, I).
parse('?'(':'(Vs,A)), E, I) :- !, quant(ex, Vs, A, E, I).
parse(all(':'(X,A)), E, I) :- !, quant(all, X, A, E, I).
parse(ex(':'(X,A)), E, I) :- !, quant(ex, X, A, E, I).
parse('='(_,_), _, _) :- !,
    throw(b2b_error('equality is not supported (use prove/1)')).
parse(F, E, at(A)) :-
    (   atom(F) -> A = F
    ;   compound(F), F =.. [P|Args], atom(P)
    ->  parse_terms(Args, E, Args1),
        A =.. [P|Args1]
    ;   throw(b2b_error('not a formula'))
    ).

parse_terms([], _, []).
parse_terms([T|Ts], E, [T1|Ts1]) :- parse_term(T, E, T1), parse_terms(Ts, E, Ts1).

parse_term(T, _, _) :- var(T), !,
    throw(b2b_error('syntax error: variables must be lowercase atoms (x, y, ...), not Prolog variables (X, Y, ...)')).
parse_term(T, E, R) :- atom(T), !,
    ( member(K-V, E), K == T -> R = V ; R = T ).
parse_term(T, _, T) :- number(T), !.
parse_term(_, _, _) :-
    throw(b2b_error('function symbols are not supported (use prove/1)')).

quant(Q, Vs, A, E, I) :- is_list(Vs), !, quant_list(Q, Vs, A, E, I).
quant(Q, X, A, E, I) :- quant_list(Q, [X], A, E, I).

quant_list(_, [], A, E, I) :- !, parse(A, E, I).
quant_list(_, [X|_], _, _, _) :- var(X), !,
    throw(b2b_error('syntax error: bound variables must be lowercase atoms (x, y, ...), not Prolog variables (X, Y, ...)')).
quant_list(Q, [X|Xs], A, E, I) :-
    atom(X), !,
    N = X,
    I =.. [Q, N, V, Body],
    quant_list(Q, Xs, A, [X-V|E], Body).
quant_list(_, _, _, _, _) :-
    throw(b2b_error('syntax error: bound variables must be lowercase atoms (x, y, ...)')).

sub_quant(all(N,_,B), M) :- ( M = N ; sub_quant(B, M) ).
sub_quant(ex(N,_,B), M)  :- ( M = N ; sub_quant(B, M) ).
sub_quant(F, M) :- compound(F), F =.. [Op|As], memberchk(Op, [not,and,or,imp,iff]),
    member(A, As), sub_quant(A, M).

% Constants of a formula (arguments that are atoms or numbers)
consts(F, Cs) :- findall(C, const_in(F, C), Cs0), sort(Cs0, Cs).
const_in(at(A), C) :- compound(A), A =.. [_|Args], member(C, Args), atomic(C).
const_in(F, C) :- compound(F), F =.. [Op|As], memberchk(Op, [not,and,or,imp,iff]),
    member(A, As), const_in(A, C).
const_in(all(_,_,B), C) :- const_in(B, C).
const_in(ex(_,_,B), C) :- const_in(B, C).

first_order(F) :- sub_quant(F, _), !.
first_order(F) :- consts(F, [_|_]).

% Instance of a quantified formula: copy, then bind the variable
inst(all(_,V,B), C, I) :- copy_term(V-B, C-I).
inst(ex(_,V,B), C, I)  :- copy_term(V-B, C-I).

same(A, B) :- A =@= B.
in_list(X, L) :- member(Y, L), Y =@= X, !.

% =========================================================================
% 2. RESOURCES: constants and steps
% =========================================================================

set_limits(Opts) :-
    option(max_constants(MC), Opts, 6),
    option(max_steps(MS), Opts, 200000),
    nb_setval(b2b_maxc, MC),
    nb_setval(b2b_steps, MS).

step_ok :-
    nb_getval(b2b_steps, S), S > 0,
    S1 is S-1, nb_setval(b2b_steps, S1).

const_ok(Cs) :- nb_getval(b2b_maxc, M), length(Cs, N), N < M.

% New constant, fresh with respect to the list Used and to the constants
% of the formula being tested.
fresh(Used, C) :-
    nb_getval(b2b_fconsts, FC),
    const_names(Cands),
    member(C, Cands), \+ memberchk(C, Used), \+ memberchk(C, FC), !.

const_names(L) :-
    findall(N, ( member(N, [a,b,c,d,e,g,h,k,m,n])
               ; between(1, 100, K), format(atom(N), "c~w", [K]) ), L).

% =========================================================================
% 3. TREES
% =========================================================================
% node(Header, Lines, Children, Mark)
%   Header : none | world(Name, Line)   (Line = yes: under a horizontal line)
%   Line   : e(Origin, Sign, Formula, Checked, Used)
%            Origin o(Kind, Id, Rule, From, NewConst)
%              Kind  new | trans (transported into a new world)
%              Id    line number, bound when the tree is printed
%              Rule  the rule that wrote the line (see rule_name/3)
%              From  the line it was obtained from (none for the root)
%              NewConst  the new name it introduces, or none
%            Sign t (asserted) | q (?, not asserted)
%            Checked/Used: variables bound while the tree is built
%   Mark   : closed | open(Sel) | limit | inner | fork
% Status : closed | open(Model, Sels) | unknown
%
% The quantifier rules are those of Bell, DeVidi & Solomon, Logical
% Options (2001): classical UI, NQ, EI (rules 2.1-2.3), intuitionistic
% IUI, IEI, ?EI, ?UI (rules 5.1-5.4).

line(S, F, Rule, From, e(o(new, _, Rule, From, none), S, F, _, _)).
line(S, F, Rule, From, C, e(o(new, _, Rule, From, C), S, F, _, _)).

% ---------------------------- Beth (classical) ----------------------------

b2b_beth(F, Opts, Tree, St) :-
    set_limits(Opts),
    consts(F, FC), nb_setval(b2b_fconsts, FC),
    nb_setval(b2b_formula, F),
    line(t, not(F), premise, none, E),
    beth_(loop, none, [E], [E], [], FC, [E], Tree, St0),
    select_open(St0, St).

% beth_(+LoopMode, +Header, +Branch, +Agenda, +Universals, +Names, +Acc,
%       -Tree, -Status)
% LoopMode = loop: UI is not applied to a name introduced by EI when the
% instance only repeats a line of the branch with that name in place of
% an older one (the tree would then go on for ever, as in Logical
% Options, p. 90).  The branch stops there (marked as a loop), and its
% countermodel is read on the names of the branch, the atoms that the
% branch leaves open being completed by a search; the model is checked.
% If no completion falsifies the formula, the branch goes on in mode full.
beth_(_, H, _, _, _, _, Acc, node(H, L, [], limit), unknown) :-
    \+ step_ok, !, reverse(Acc, L).
beth_(_, H, B, _, _, _, Acc, node(H, L, [], closed), closed(U)) :-
    beth_clash(B, Cl), !, reverse(Acc, L),
    used_close(Cl, B, U).
beth_(LM, H, B, Ag0, Gs0, Cs, Acc, Tree, St) :-
    beth_sort(Ag0, Gs0, Ag, Gs),
    (   Ag \== []
    ->  beth_pick(Ag, B, E, Rest, Kind),
        beth_apply(Kind, LM, E, H, B, Rest, Gs, Cs, Acc, Tree, St)
    ;   Gs \== [], Cs == []
    ->  % UI, clause 2: no name on the path yet, choose one
        Gs = [G|_], G = e(_,_,X,_,u), fresh([], C), inst(X, C, I),
        line(t, I, ui, G, C, NE),
        beth_(LM, H, [NE|B], [NE], Gs, [C], [NE|Acc], Tree, St)
    ;   beth_gamma(LM, Gs, B, Cs, G, I)
    ->  G = e(_,_,_,_,u),
        add_lines([I], ui, G, B, [], Acc, B1, Ag1, Acc1),
        beth_(LM, H, B1, Ag1, Gs, Cs, Acc1, Tree, St)
    ;   LM == loop, loop_instances(Gs, B, Cs, Skipped), Skipped \== []
    ->  (   loop_model(B, Cs, M)
        ->  reverse(Acc, L),
            Tree = node(H, L, [], open_loop(Sel, Skipped)),
            St = open(M, [Sel])
        ;   beth_(full, H, B, [], Gs, Cs, Acc, Tree, St) )
    ;   reverse(Acc, L),
        Tree = node(H, L, [], open(Sel)),
        beth_model(B, Cs, M),
        St = open(M, [Sel])
    ).

beth_clash(B, Cl) :-
    member(E1, B), E1 = e(_,_,X,_,U1),
    (   X == bot -> U1 = u, Cl = [E1]
    ;   member(E2, B), E2 = e(_,_,not(Y),_,U2), same(X, Y) -> U1 = u, U2 = u, Cl = [E1, E2] ).

% literals leave the agenda; universal formulas go to the gamma list
beth_sort([], Gs, [], Gs).
beth_sort([E|Es], Gs0, Ag, Gs) :-
    E = e(_,_,X,_,_),
    (   beth_literal(X) -> beth_sort(Es, Gs0, Ag, Gs)
    ;   X = all(_,_,_)
    ->  ( member(G, Gs0), G == E -> Gs1 = Gs0 ; append(Gs0, [E], Gs1) ),
        beth_sort(Es, Gs1, Ag, Gs)
    ;   Ag = [E|Ag1], beth_sort(Es, Gs0, Ag1, Gs) ).

beth_literal(bot).
beth_literal(at(_)).
beth_literal(not(at(_))).
beth_literal(not(bot)).

beth_kind(not(not(A)), alpha(dn, [A])).
beth_kind(and(A,B), alpha(and, [A,B])).
beth_kind(not(or(A,B)), alpha(nor, [not(A),not(B)])).
beth_kind(not(imp(A,B)), alpha(nimp, [A,not(B)])).
beth_kind(not(all(N,V,B)), alpha(nq, [ex(N,V2,not(B2))])) :- copy_term(V-B, V2-B2).
beth_kind(not(ex(N,V,B)), alpha(nq, [all(N,V2,not(B2))])) :- copy_term(V-B, V2-B2).
beth_kind(ex(N,V,B), delta(ex(N,V,B))).
beth_kind(or(A,B), beta(or, [A],[B])).
beth_kind(not(and(A,B)), beta(nand, [not(A)],[not(B)])).
beth_kind(imp(A,B), beta(imp, [not(A)],[B])).
beth_kind(iff(A,B), beta(iff, [A,B],[not(A),not(B)])).
beth_kind(not(iff(A,B)), beta(niff, [A,not(B)],[not(A),B])).

% Strategy (it does not change the verdicts, only the size of the trees):
% non-branching rules first, then EI, then the branching rule that closes
% the most branches at once.
beth_pick(Ag, B, E, Rest, K) :-
    (   select(E, Ag, Rest), E = e(_,_,X,_,_), beth_kind(X, K), K = alpha(_,_) -> true
    ;   select(E, Ag, Rest), E = e(_,_,X,_,_), beth_kind(X, K), K = delta(_) -> true
    ;   findall(Sc-Ix, ( nth1(Ix, Ag, e(_,_,X0,_,_)), beth_kind(X0, beta(_,Y1,Y2)),
                         closing(Y1, B, C1), closing(Y2, B, C2), Sc is -(C1+C2) ), Scored),
        keysort(Scored, [_-Ix1|_])           % indices: findall copies terms
    ->  nth1(Ix1, Ag, E), selectchk_eq(E, Ag, Rest), E = e(_,_,X,_,_), beth_kind(X, K)
    ;   Ag = [E|Rest], E = e(_,_,X,_,_), beth_kind(X, K) ).

selectchk_eq(E, [F|L], L) :- F == E, !.
selectchk_eq(E, [F|L], [F|R]) :- selectchk_eq(E, L, R).

% 1 if one of the formulas closes the path at once, 0 otherwise
closing(Ys, B, 1) :- member(Y, Ys), contradicts(Y, B), !.
closing(_, _, 0).

contradicts(bot, _) :- !.
contradicts(not(Y), B) :- member(e(_,_,Z,_,_), B), same(Y, Z), !.
contradicts(Y, B) :- member(e(_,_,not(Z),_,_), B), same(Y, Z), !.

beth_apply(alpha(R, Ys), LM, E, H, B, Rest, Gs, Cs, Acc, Tree, St) :-
    E = e(_,_,_,c,u),
    add_lines(Ys, R, E, B, Rest, Acc, B1, Ag1, Acc1),
    beth_(LM, H, B1, Ag1, Gs, Cs, Acc1, Tree, St).
beth_apply(delta(Q), LM, E, H, B, Rest, Gs, Cs, Acc, Tree, St) :-
    (   member(C, Cs), inst(Q, C, I), member(e(_,_,Y,_,UY), B), same(Y, I)
    ->  % EI: an instance is already on the path; tick, no new name
        E = e(_,_,_,c,u), UY = u,
        beth_(LM, H, B, Rest, Gs, Cs, Acc, Tree, St)
    ;   const_ok(Cs)
    ->  E = e(_,_,_,c,u),
        fresh(Cs, C), inst(Q, C, I),
        line(t, I, ei, E, C, NE),
        append(Rest, [NE], Ag1),
        beth_(LM, H, [NE|B], Ag1, Gs, [C|Cs], [NE|Acc], Tree, St)
    ;   reverse(Acc, L), Tree = node(H, L, [], limit), St = unknown ).
beth_apply(beta(R, Y1, Y2), LM, E, H, B, Rest, Gs, Cs, Acc, Tree, St) :-
    add_lines(Y1, R, E, B, Rest, [], B1, Ag1, Acc1),
    add_lines(Y2, R, E, B, Rest, [], B2, Ag2, Acc2),
    reverse(Acc, L),
    beth_(LM, none, B1, Ag1, Gs, Cs, Acc1, T1, S1),
    (   unneeded(S1, Acc1)
    ->  keep_branch(H, L, Acc1, T1, Tree), St = S1
    ;   beth_(LM, none, B2, Ag2, Gs, Cs, Acc2, T2, S2),
        (   unneeded(S2, Acc2)
        ->  keep_branch(H, L, Acc2, T2, Tree), St = S2
        ;   E = e(_,_,_,c,u),
            Tree = node(H, L, [T1,T2], inner),
            join_branches(S1, S2, St) ) ).

% UI: a universal formula and a name whose instance is not on the path.
% Universal formulas whose instances introduce new names (an EI or NQ
% inside) are instantiated last, so that the others can close the path
% first.
beth_gamma(LM, Gs, B, Cs0, G, I) :-
    reverse(Cs0, Cs),
    partition([e(_,_,X,_,_)]>>(\+ generative(X)), Gs, Plain, Gen),
    append(Plain, Gen, Ordered),
    findall(s(S0, K, J),
            ( nth1(K, Ordered, e(_,_,X,_,_)),
              nth1(J, Cs, C), inst(X, C, I0),
              \+ ( member(e(_,_,Y,_,_), B), same(Y, I0) ),
              \+ ( LM == loop, loop_repeat(I0, C, B, Cs0, _) ),
              gamma_score(I0, B, S0) ),
            Cands),
    Cands \== [],
    msort(Cands, [s(_, K1, J1)|_]),           % indices: findall copies terms
    nth1(K1, Ordered, G), G = e(_,_,X1,_,_),
    nth1(J1, Cs, C1), inst(X1, C1, I).

% instances that close the path, or whose branching closes a branch, first
gamma_score(I, B, 0) :- contradicts(I, B), !.
gamma_score(I, B, 1) :- beth_kind(I, beta(_, Y1, Y2)),
    ( closing(Y1, B, 1) ; closing(Y2, B, 1) ), !.
gamma_score(_, _, 2).

generative(F) :- sub_term(S, F), compound(S),
    ( S = ex(_,_,_) ; S = not(all(_,_,_)) ), !.

% the instance I (for the name C) repeats a line of the branch, with C in
% place of an older name O, and C was introduced by EI: it would start
% the same loop again
loop_repeat(I, C, B, Cs, O) :-
    member(e(o(new,_,ei,_,C1),_,_,_,_), B), C1 == C, !,
    nth1(K, Cs, C), nth1(K2, Cs, O), K2 > K,          % O older than C
    subst_name(I, C, O, I2),
    member(e(_,_,Y,_,_), B), same(Y, I2), !.

% the instances that the loop check left out
loop_instances(Gs, B, Cs, Skipped) :-
    findall(I-O, ( member(e(_,_,X,_,_), Gs), member(C, Cs), inst(X, C, I),
                   \+ ( member(e(_,_,Y,_,_), B), same(Y, I) ),
                   loop_repeat(I, C, B, Cs, O) ), Skipped).

subst_name(at(A), C, O, at(A2)) :- !,
    ( compound(A) -> A =.. [P|Args], maplist(subst_arg(C, O), Args, Args2), A2 =.. [P|Args2] ; A2 = A ).
subst_name(F, _, _, F) :- var(F), !.
subst_name(all(N,V,B), C, O, all(N,V,B2)) :- !, subst_name(B, C, O, B2).
subst_name(ex(N,V,B), C, O, ex(N,V,B2)) :- !, subst_name(B, C, O, B2).
subst_name(F, C, O, F2) :- compound(F), !, F =.. [Op|As], subst_names(As, C, O, As2), F2 =.. [Op|As2].

subst_name(F, _, _, F).

subst_arg(C, O, X, Y) :- ( X == C -> Y = O ; Y = X ).

subst_names([], _, _, []).
subst_names([X|Xs], C, O, [Y|Ys]) :- subst_name(X, C, O, Y), subst_names(Xs, C, O, Ys).

% A countermodel on the names of the branch: the atoms asserted on the
% branch are true, the negated ones false, the others are chosen by a
% search (fewest true atoms first); the formula must be false in it.
loop_model(B, Cs, mloop(Dom, Atoms, Fixed, NegFixed, Added)) :-
    nb_getval(b2b_formula, F),
    reverse(Cs, Dom),
    findall(A, member(e(_,_,at(A),_,_), B), Ts0), sort(Ts0, Fixed),
    findall(A, member(e(_,_,not(at(A)),_,_), B), Fs0), sort(Fs0, NegFixed),
    preds(F, Ps),
    findall(A, ( member(P/N, Ps), length(Args, N), members_of(Args, Dom),
                 A =.. [P|Args] ), All0), sort(All0, All),
    subtract(All, Fixed, R1), subtract(R1, NegFixed, Free),
    length(Free, NF), NF =< 16,
    between(0, NF, K), comb(K, Free, Added),
    append(Fixed, Added, As0), sort(As0, Atoms),
    \+ b2b_classical_true(m(Dom, Atoms), F), !.

members_of([], _).
members_of([X|Xs], D) :- member(X, D), members_of(Xs, D).

comb(0, _, []) :- !.
comb(K, [X|Xs], [X|Ys]) :- K1 is K-1, comb(K1, Xs, Ys).
comb(K, [_|Xs], Ys) :- K > 0, comb(K, Xs, Ys).

preds(F, Ps) :- findall(P/N, ( sub_term(S, F), compound(S), S = at(A),
                               ( atom(A) -> P = A, N = 0 ; functor(A, P, N) ) ), Ps0),
    sort(Ps0, Ps).

add_lines([], _, _, B, Ag, Acc, B, Ag, Acc).
add_lines([Y|Ys], R, From, B, Ag, Acc, B2, Ag2, Acc2) :-
    (   member(e(_,_,Z,_,_), B), same(Z, Y)
    ->  add_lines(Ys, R, From, B, Ag, Acc, B2, Ag2, Acc2)
    ;   line(t, Y, R, From, E), append(Ag, [E], Ag1),
        add_lines(Ys, R, From, [E|B], Ag1, [E|Acc], B2, Ag2, Acc2) ).

% domain: the names of the path (one arbitrary name if there is none:
% then no quantified formula is on the path)
beth_model(B, Cs, m(Dom, Atoms)) :-
    ( Cs == [] -> fresh([], A0), Dom = [A0] ; reverse(Cs, Dom) ),
    findall(A, member(e(_,_,at(A),_,_), B), As0), sort(As0, Atoms).

join_branches(S1, S2, St) :-
    (   S1 = open(_,_) -> St = S1
    ;   S2 = open(_,_) -> St = S2
    ;   S1 = closed(U1), S2 = closed(U2) -> union_ids(U1, U2, U), St = closed(U)
    ;   St = unknown ).

% ----- Pruning of unneeded branchings -------------------------------------
% A closed tree carries the set of the lines its closure uses: the lines of
% the clashes, the lines they were obtained from (transitively), and the
% lines that introduce the names they contain.  If a branch below a
% branching closes without using any line the branching added to it, the
% branching was not needed: it is left out, with the lines obtained from
% the lines it added, and the other branch is not developed (the closed
% branch closes the path above it as it stands).  Sets are lists of the
% (unbound) identifiers of the lines.

from_entry(dep(E, _), E) :- !.
from_entry(E, E).

entry_deps(e(o(_,_,_,From,_),_,_,_,_), Ds) :-
    (   From = dep(A, B) -> Ds = [A, B]
    ;   From = e(_,_,_,_,_) -> Ds = [From]
    ;   Ds = [] ).

entry_id(e(o(_,Id,_,_,_),_,_,_,_), Id).

memq(X, [Y|Ys]) :- ( X == Y -> true ; memq(X, Ys) ).

union_ids([], U, U).
union_ids([X|Xs], U0, U) :- ( memq(X, U0) -> union_ids(Xs, U0, U) ; union_ids(Xs, [X|U0], U) ).

% the lines Es with all the lines they were obtained from
anc_closure([], Ids, Es, Ids, Es).
anc_closure([E|Es0], Ids0, Acc0, Ids, Acc) :-
    entry_id(E, Id),
    (   memq(Id, Ids0) -> anc_closure(Es0, Ids0, Acc0, Ids, Acc)
    ;   entry_deps(E, Ds), append(Ds, Es0, Es1),
        anc_closure(Es1, [Id|Ids0], [E|Acc0], Ids, Acc) ).

% used_close(+Seeds, +Pool, -Ids): the lines used by a closure, with the
% lines (in Pool or among the lines they come from) that introduce
% their names
used_close(Seeds, Pool, Ids) :-
    anc_closure(Seeds, [], [], Ids0, Es0),
    used_names(Es0, Pool, Ids0, Ids).

used_names(Es, Pool, Ids0, Ids) :-
    findall(C, ( member(e(_,_,F,_,_), Es), const_in(F, C) ), Cs0), sort(Cs0, Cs),
    name_intros(Cs, Es, Pool, Is),       % no findall: it would copy the lines
    new_entries(Is, Ids0, New),
    (   New == []
    ->  Ids = Ids0
    ;   anc_closure(New, Ids0, Es, Ids1, Es1),
        used_names(Es1, Pool, Ids1, Ids) ).

name_intros([], _, _, []).
name_intros([C|Cs], Es, Pool, Is) :-
    ( name_intro(C, Es, Pool, I) -> Is = [I|Is1] ; Is = Is1 ),
    name_intros(Cs, Es, Pool, Is1).

% (no lambda here: yall would copy the identifiers, which are variables)
new_entries([], _, []).
new_entries([I|Is], Ids, New) :-
    entry_id(I, Id),
    ( memq(Id, Ids) -> New = New1 ; New = [I|New1] ),
    new_entries(Is, Ids, New1).

name_intro(C, Es, Pool, I) :-
    (   member(E, Es) ; member(E, Pool) ),
    src_root(E, I), I = e(o(_,_,_,_,NC),_,_,_,_), NC == C, !.

src_root(E, R) :-
    (   E = e(o(trans,_,_,From,_),_,_,_,_), From = e(_,_,_,_,_) -> src_root(From, R) ; R = E ).

% the branch closed without the lines New added by the branching
unneeded(closed(U), New) :-
    \+ ( member(E, New), entry_id(E, Id), memq(Id, U) ).

% keep the closed branch only, without the lines obtained from New
keep_branch(H, L, New, node(_, L1, Ch1, Mk1), node(H, L2, Ch2, Mk1)) :-
    maplist(entry_id, New, NIds),
    prune_lines(L1, NIds, L1p), append(L, L1p, L2),
    maplist(prune_tree(NIds), Ch1, Ch2).

prune_tree(NIds, node(H, L, Ch, Mk), node(H, L1, Ch1, Mk)) :-
    prune_lines(L, NIds, L1),
    maplist(prune_tree(NIds), Ch, Ch1).

prune_lines(L, NIds, L1) :- exclude(derived_from(NIds), L, L1).

derived_from(NIds, E) :-
    anc_closure([E], [], [], Ids, _),
    member(Id, Ids), memq(Id, NIds), !.

% the leaves of the chosen open branches are marked (shown as \odot)
select_open(open(M, Sels), open(M)) :- !, maplist(=(sel), Sels).
select_open(closed(_), closed) :- !.
select_open(S, S).

% ------------------------- Bell (intuitionistic) -------------------------

% The domains start with the names of the formula; a name is chosen when
% a quantifier rule needs one (IUI and ?EI, clause 2).  If the tree is
% open and some world of the countermodel has an empty domain, the tree
% is rebuilt with a name in the domain of the first world, because the
% domains of Kripke models are not empty.
b2b_bell(F, Opts, Tree, St) :-
    consts(F, FC),
    bell_run(F, Opts, FC, Tree0, St0),
    (   first_order(F), St0 = open(K, _), empty_domain(K)
    ->  fresh(FC, A),
        bell_run(F, Opts, [A|FC], Tree1, St1)
    ;   Tree1 = Tree0, St1 = St0 ),
    select_open(St1, St),
    untick_tree(Tree1, Tree).

% In Bell trees only ?-formulas are ticked: an asserted formula stays
% active, since it is transported into every later state of knowledge
% (Logical Options, ch. 5).  The lines keep their identity (o/5 term),
% so that the numbering and the references between lines are unchanged.
untick_tree(node(H, L, Ch, Mk), node(H, L1, Ch1, Mk)) :-
    maplist(untick_line, L, L1),
    maplist(untick_tree, Ch, Ch1).

untick_line(e(O, t, F, _, U), e(O, t, F, n, U)) :- !.
untick_line(E, E).

bell_run(F, Opts, D, Tree, St) :-
    set_limits(Opts),
    consts(F, FC), nb_setval(b2b_fconsts, FC),
    nb_setval(b2b_worlds, 0),
    line(q, F, premise, none, E),
    bw(w0, world(w0, no), [], [], [E], [E], [], D, [E], Tree, St).

empty_domain(k(_, [], _, _)) :- !.
empty_domain(k(_, _, _, Ks)) :- member(K, Ks), empty_domain(K), !.

% bw(+World, +Header, +T, +TAgenda, +Q, +QAgenda, +Fork, +Domain, +Acc,
%    -Tree, -Status)
bw(_, H, _, _, _, _, _, _, Acc, node(H, L, [], limit), unknown) :-
    \+ step_ok, !, reverse(Acc, L).
bw(_, H, T, _, Q, _, _, _, Acc, node(H, L, [], closed), closed(U)) :-
    bell_clash(T, Q, Cl), !, reverse(Acc, L),
    append(T, Q, Pool), used_close(Cl, Pool, U).
% Order of the steps in a world (the saturation of the world is the same
% whatever the order, so that the verdicts do not depend on it; the order
% only keeps the trees small):
%   1. asserted formulas that do not branch, and branchings that close
%      a branch at once;
%   2. ?-formulas;
%   3. instances (IUI, ?EI) that close a branch, or give a branching that
%      does;
%   4. the other asserted formulas that branch;
%   5. the other instances;
%   6. the fork.
bw(W, H, T, TAg0, Q, QAg, Fk, D, Acc, Tree, St) :-
    exclude([e(_,_,X,_,_)]>>t_inert(X), TAg0, TAg),
    (   select(E, TAg, Rest), E = e(_,_,X,_,_), t_linear(X) -> true
    ;   bell_best_split(TAg, T, Q, Ix)
    ->  nth1(Ix, TAg, E), selectchk_eq(E, TAg, Rest), E = e(_,_,X,_,_) ), !,
    t_step(X, E, W, H, T, Rest, Q, QAg, Fk, D, Acc, Tree, St).
bw(W, H, T, TAg0, Q, QAg0, Fk, D, Acc, Tree, St) :-
    QAg0 \== [], !,
    (   select(E, QAg0, QAg), E = e(_,_,or(_,_),_,_) -> true
    ;   QAg0 = [E|QAg] ),
    q_rule(E, W, H, T, TAg0, Q, QAg, Fk, D, Acc, Tree, St).
bw(W, H, T, TAg0, Q, [], Fk, D, Acc, Tree, St) :-
    D == [], bell_gamma_formula(T, Q, G, Kind), !,
    % IUI / ?EI, clause 2: no name in the world yet, choose one
    fresh([], C), G = e(_,_,X,_,u), inst(X, C, I),
    (   Kind == iui
    ->  line(t, I, iui, G, C, NE), T1 = [NE|T], Q1 = Q, append(TAg0, [NE], TAg1), QAg1 = []
    ;   line(q, I, qei, G, C, NE), T1 = T, Q1 = [NE|Q], TAg1 = TAg0, QAg1 = [NE] ),
    bw(W, H, T1, TAg1, Q1, QAg1, Fk, [C], [NE|Acc], Tree, St).
bw(W, H, T, TAg0, Q, [], Fk, D, Acc, Tree, St) :-
    bell_gamma(T, Q, D, G, NewT, NewQ, Rule, Score), Score < 2, !,
    gamma_step(G, NewT, NewQ, Rule, W, H, T, TAg0, Q, Fk, D, Acc, Tree, St).
bw(_W, H, T, TAg0, Q, [], Fk, D, Acc, Tree, St) :-
    % a prong that closes now closes the branch, whatever the rest of the
    % world gives (it would only add asserted formulas to the prong)
    Fk \== [],
    (   exclude([e(_,_,X,_,_)]>>t_inert(X), TAg0, [_|_])
    ;   bell_gamma(T, Q, D, _, _, _, _, _) ),
    reverse(Fk, Fks), member(E, Fks),
    closing_prong(T, D, E), !,
    reverse(Acc, L),
    prong(T, D, E, Tr, closed(U0)),
    used_close([E], T, UE), union_ids(U0, UE, U),
    Tree = node(H, L, [Tr], fork), St = closed(U).
bw(W, H, T, TAg0, Q, [], Fk, D, Acc, Tree, St) :-
    exclude([e(_,_,X,_,_)]>>t_inert(X), TAg0, TAg), TAg = [E|Rest], !,
    E = e(_,_,X,_,_),
    t_step(X, E, W, H, T, Rest, Q, [], Fk, D, Acc, Tree, St).
bw(W, H, T, _, Q, [], Fk, D, Acc, Tree, St) :-
    (   bell_gamma(T, Q, D, G, NewT, NewQ, Rule, _)
    ->  gamma_step(G, NewT, NewQ, Rule, W, H, T, [], Q, Fk, D, Acc, Tree, St)
    ;   fork(W, H, T, Fk, D, Acc, Tree, St) ).

% does this prong close? (tested without leaving any binding behind)
closing_prong(T, D, E) :-
    nb_getval(b2b_worlds, N),
    (   \+ \+ ( prong(T, D, E, _, S), S = closed(_) )
    ->  nb_setval(b2b_worlds, N)
    ;   nb_setval(b2b_worlds, N), fail ).

t_step(X, E, W, H, T, Rest, Q, QAg, Fk, D, Acc, Tree, St) :-
    (   t_satisfied(X, T, D)
    ->  bw(W, H, T, Rest, Q, QAg, Fk, D, Acc, Tree, St)
    ;   t_rule(X, E, W, H, T, Rest, Q, QAg, Fk, D, Acc, Tree, St) ).

gamma_step(G, NewT, NewQ, Rule, W, H, T, TAg0, Q, Fk, D, Acc, Tree, St) :-
    G = e(_,_,_,_,u),
    ext(NewT, NewQ, Rule, G, T, TAg0, Q, [], Acc, T1, TAg1, Q1, QAg1, Acc1),
    bw(W, H, T1, TAg1, Q1, QAg1, Fk, D, Acc1, Tree, St).

% Strategy (it does not change the verdicts, only the size of the trees):
% among the asserted formulas that branch, the one with the most branches
% that close at once; among the instances of IUI, one that closes.
bell_best_split(TAg, T, Q, Ix) :-
    findall(Sc-I, ( nth1(I, TAg, e(_,_,X,_,_)), t_branches(X, B1, B2),
                    bell_closes(B1, T, Q, C1), bell_closes(B2, T, Q, C2),
                    Sc is -(C1+C2), Sc < 0 ), L),
    keysort(L, [_-Ix|_]).

t_branches(or(A,B), [A]-[], [B]-[]).
t_branches(imp(A,B), []-[A], [B]-[]).
t_branches(iff(A,B), [A,B]-[], []-[A,B]).

bell_closes(Ts-Qs, T, Q, 1) :-
    (   member(X, Ts), ( X == bot ; in_q(X, Q) )
    ;   member(X, Qs), in_t(X, T) ), !.
bell_closes(_, _, _, 0).

bell_clash(T, Q, Cl) :-
    member(E1, T), E1 = e(_,t,X,_,U1),
    (   X == bot -> U1 = u, Cl = [E1]
    ;   member(E2, Q), E2 = e(_,q,Y,_,U2), same(X, Y) -> U1 = u, U2 = u, Cl = [E1, E2] ).

bell_gamma_formula(T, _, G, iui) :- member(G, T), G = e(_,t,all(_,_,_),_,_), !.
bell_gamma_formula(_, Q, G, qei) :- member(G, Q), G = e(_,q,ex(_,_,_),_,_), !.

iui_score(I, _, Q, 0) :- in_q(I, Q), !.
iui_score(I, T, Q, 1) :- t_branches(I, B1, B2),
    ( bell_closes(B1, T, Q, 1) ; bell_closes(B2, T, Q, 1) ), !.
iui_score(_, _, _, 2).

t_inert(bot).
t_inert(at(_)).
t_inert(all(_,_,_)).              % handled by the gamma step (IUI)

t_linear(and(_,_)).
t_linear(not(_)).
t_linear(ex(_,_,_)).

% an asserted formula already satisfied in the world (no new information)
t_satisfied(and(A,B), T, _) :- in_t(A, T), in_t(B, T).
t_satisfied(or(A,B), T, _)  :- ( in_t(A, T) ; in_t(B, T) ), !.
t_satisfied(imp(_,B), T, _) :- in_t(B, T).
t_satisfied(iff(A,B), T, _) :- in_t(A, T), in_t(B, T).
t_satisfied(ex(N,V,B), T, D) :-          % IEI: an instance is already there
    member(C, D), inst(ex(N,V,B), C, I), in_t(I, T), !.

in_t(X, T) :- member(e(_,t,Y,_,_), T), same(X, Y), !.

% ?X is already satisfied in the world: the world cannot force X, because
% ?X is written there, or because X denies an asserted formula
q_satisfied(X, _, Q) :- member(e(_,q,Y,_,U), Q), same(X, Y), !, U = u.
q_satisfied(not(A), T, _) :- member(e(_,t,Y,_,U), T), same(A, Y), !, U = u.
q_satisfied(imp(A,B), T, Q) :- in_t(A, T), q_satisfied(B, T, Q), !.
q_satisfied(and(A,B), T, Q) :- ( q_satisfied(A, T, Q) ; q_satisfied(B, T, Q) ), !.
q_satisfied(or(A,B), T, Q) :- q_satisfied(A, T, Q), q_satisfied(B, T, Q).
in_q(X, Q) :- member(e(_,q,Y,_,_), Q), same(X, Y), !.

t_rule(and(A,B), E, W, H, T, TAg, Q, QAg, Fk, D, Acc, Tree, St) :-
    E = e(_,_,_,c,u),
    ext([A,B], [], and, E, T, TAg, Q, QAg, Acc, T1, TAg1, Q1, QAg1, Acc1),
    bw(W, H, T1, TAg1, Q1, QAg1, Fk, D, Acc1, Tree, St).
t_rule(not(A), E, W, H, T, TAg, Q, QAg, Fk, D, Acc, Tree, St) :-
    E = e(_,_,_,c,u),
    ext([], [A], neg, E, T, TAg, Q, QAg, Acc, T1, TAg1, Q1, QAg1, Acc1),
    bw(W, H, T1, TAg1, Q1, QAg1, Fk, D, Acc1, Tree, St).
t_rule(ex(N,V,B), E, W, H, T, TAg, Q, QAg, Fk, D, Acc, Tree, St) :-
    (   const_ok(D)
    ->  E = e(_,_,_,c,u),
        fresh(D, C), inst(ex(N,V,B), C, I),
        line(t, I, iei, E, C, NE),
        append(TAg, [NE], TAg1),
        bw(W, H, [NE|T], TAg1, Q, QAg, Fk, [C|D], [NE|Acc], Tree, St)
    ;   reverse(Acc, L), Tree = node(H, L, [], limit), St = unknown ).
t_rule(or(A,B), E, W, H, T, TAg, Q, QAg, Fk, D, Acc, Tree, St) :-
    split(W, H, [A]-[], [B]-[], or, E, T, TAg, Q, QAg, Fk, D, Acc, Tree, St).
t_rule(imp(A,B), E, W, H, T, TAg, Q, QAg, Fk, D, Acc, Tree, St) :-
    split(W, H, []-[A], [B]-[], imp, E, T, TAg, Q, QAg, Fk, D, Acc, Tree, St).
t_rule(iff(A,B), E, W, H, T, TAg, Q, QAg, Fk, D, Acc, Tree, St) :-
    split(W, H, [A,B]-[], []-[A,B], iff, E, T, TAg, Q, QAg, Fk, D, Acc, Tree, St).

q_rule(E, W, H, T, TA, Q, QAg, Fk, D, Acc, Tree, St) :-
    E = e(_,q,Y,Chk,Used),
    (   ( Y == bot ; Y = at(_) ; Y = ex(_,_,_) )      % ex: gamma step (?EI)
    ->  bw(W, H, T, TA, Q, QAg, Fk, D, Acc, Tree, St)
    ;   Y = or(A,B)
    ->  Chk = c, Used = u,
        ext([], [A,B], qor, E, T, TA, Q, QAg, Acc, T1, TA1, Q1, QAg1, Acc1),
        bw(W, H, T1, TA1, Q1, QAg1, Fk, D, Acc1, Tree, St)
    ;   Y = and(A,B)
    ->  (   ( in_q(A, Q) ; in_q(B, Q) )
        ->  Chk = c, Used = u, bw(W, H, T, TA, Q, QAg, Fk, D, Acc, Tree, St)
        ;   split(W, H, []-[A], []-[B], qand, E, T, TA, Q, QAg, Fk, D, Acc, Tree, St) )
    ;   Y = iff(A,B)                                  % local: before the fork
    ->  (   ( in_q(imp(A,B), Q) ; in_q(imp(B,A), Q) )
        ->  Chk = c, Used = u, bw(W, H, T, TA, Q, QAg, Fk, D, Acc, Tree, St)
        ;   split(W, H, []-[imp(A,B)], []-[imp(B,A)], qiff, E, T, TA, Q, QAg, Fk, D, Acc, Tree, St) )
    ;   Y = imp(A,B), member(EA, T), EA = e(_,t,A2,_,UA), same(A, A2)
    ->  Chk = c, Used = u, UA = u,                    % R3: economy
        ext([], [B], econ, dep(E, EA), T, TA, Q, QAg, Acc, T1, TA1, Q1, QAg1, Acc1),
        bw(W, H, T1, TA1, Q1, QAg1, Fk, D, Acc1, Tree, St)
    ;   Y = not(A), member(EA, T), EA = e(_,t,A2,_,UA), same(A, A2)
    ->  Chk = c, Used = u, UA = u,                    % R3: satisfied
        bw(W, H, T, TA, Q, QAg, Fk, D, Acc, Tree, St)
    ;   Y = all(_,_,_), member(C, D), inst(Y, C, I), q_satisfied(I, T, Q)
    ->  Chk = c, Used = u,                            % R3: satisfied
        bw(W, H, T, TA, Q, QAg, Fk, D, Acc, Tree, St)
    ;   bw(W, H, T, TA, Q, QAg, [E|Fk], D, Acc, Tree, St)   % to the fork
    ).

% gamma step: an asserted ![x]:A (IUI) or a ??[x]:A (?EI) not yet
% instantiated with some name of the world
bell_gamma(T, Q, D0, G, NewT, NewQ, Rule, Score) :-
    reverse(D0, D),
    findall(s(Sc, iui, K, J), ( nth1(K, T, e(_,t,X,_,_)), X = all(_,_,_),
                                nth1(J, D, C), inst(X, C, I0), \+ in_t(I0, T),
                                iui_score(I0, T, Q, Sc) ), C1s),
    findall(s(Sc, qei, K, J), ( nth1(K, Q, e(_,q,X,_,_)), X = ex(_,_,_),
                                nth1(J, D, C), inst(X, C, I0), \+ in_q(I0, Q),
                                qei_score(I0, T, Sc) ), C2s),
    append(C1s, C2s, Cands),
    msort(Cands, [s(Score, Rule, K1, J1)|_]),   % indices: findall copies terms
    nth1(J1, D, C1),
    (   Rule == iui
    ->  nth1(K1, T, G), G = e(_,t,X1,_,_), inst(X1, C1, I), NewT = [I], NewQ = []
    ;   nth1(K1, Q, G), G = e(_,q,X1,_,_), inst(X1, C1, I), NewT = [], NewQ = [I] ).

% ?EI: an instance that is already asserted closes at once
qei_score(I, T, 0) :- in_t(I, T), !.
qei_score(_, _, 1).

split(W, H, T1s-Q1s, T2s-Q2s, R, From, T, TAg, Q, QAg, Fk, D, Acc, Tree, St) :-
    ext(T1s, Q1s, R, From, T, TAg, Q, QAg, [], Ta, TAga, Qa, QAga, Acca),
    ext(T2s, Q2s, R, From, T, TAg, Q, QAg, [], Tb, TAgb, Qb, QAgb, Accb),
    reverse(Acc, L),
    bw(W, none, Ta, TAga, Qa, QAga, Fk, D, Acca, Tr1, S1),
    (   unneeded(S1, Acca)
    ->  keep_branch(H, L, Acca, Tr1, Tree), St = S1
    ;   bw(W, none, Tb, TAgb, Qb, QAgb, Fk, D, Accb, Tr2, S2),
        (   unneeded(S2, Accb)
        ->  keep_branch(H, L, Accb, Tr2, Tree), St = S2
        ;   From = e(_,_,_,c,u),
            Tree = node(H, L, [Tr1, Tr2], inner),
            join_branches(S1, S2, St) ) ).

% The fork: one prong per ?(A => B), ?~A, ?![x]:A; a closed prong closes
% the branch, and the remaining prongs are not developed.
fork(W, H, T, Fk0, D, Acc, Tree, St) :-
    reverse(Acc, L),
    atoms_t(T, V), reverse(D, Dom),
    (   Fk0 == []
    ->  Tree = node(H, L, [], open(Sel)), St = open(k(W, Dom, V, []), [Sel])
    ;   reverse(Fk0, Fk),
        prongs(Fk, T, D, Trees, Sts),
        Tree = node(H, L, Trees, fork),
        (   member(closed(U0), Sts), closing_entry(Fk, Sts, EC)
        ->  used_close([EC], T, UE), union_ids(U0, UE, U), St = closed(U)
        ;   memberchk(unknown, Sts) -> St = unknown
        ;   open_parts(Sts, Ks, Sels),       % no findall: it would copy Sels
            St = open(k(W, Dom, V, Ks), Sels) )
    ).

% the ?-formula of the prong that closed
closing_entry([E|Es], [S|Ss], EC) :-
    ( S = closed(_) -> EC = E ; closing_entry(Es, Ss, EC) ).

open_parts([], [], []).
open_parts([open(K, Ss)|Sts], [K|Ks], Sels) :-
    open_parts(Sts, Ks, Sels0), append(Ss, Sels0, Sels).

prongs([], _, _, [], []).
prongs([E|Es], T, D, [Tr|Trs], [S|Ss]) :-
    prong(T, D, E, Tr, S),
    ( S = closed(_) -> Trs = [], Ss = [] ; prongs(Es, T, D, Trs, Ss) ).

transported(E0, e(o(trans, _, transport, Src, none), t, X, _, _)) :-
    E0 = e(_, t, X, _, _),
    written_source(E0, Src).

% the line a transported formula refers to: the last copy that is written
% (a transported copy is written only if it is used in its world)
written_source(E, Src) :-
    (   E = e(o(trans, _, _, From, _), _, _, _, U), var(U)
    ->  written_source(From, Src)
    ;   Src = E ).

prong(T, D, E, Tree, St) :-
    E = e(_,q,Y,c,u),
    nb_getval(b2b_worlds, N0), N is N0+1, nb_setval(b2b_worlds, N),
    format(atom(W), "w~w", [N]),
    include([e(_,S,_,_,_)]>>(S == t), T, TT),
    maplist(transported, TT, Tr),                             % TRANSPORT
    (   Y = imp(A,B) -> line(t, A, qimp, E, EA), line(q, B, qimp, E, EB),
        Lines = [EA,EB], T1 = [EA|Tr], Q1 = [EB], D1 = D, Ok = true
    ;   Y = not(A)   -> line(t, A, qneg, E, EA),
        Lines = [EA], T1 = [EA|Tr], Q1 = [], D1 = D, Ok = true
    ;   Y = all(_,_,_),
        (   const_ok(D)
        ->  fresh(D, C), inst(Y, C, I), line(q, I, qui, E, C, EI),
            Lines = [EI], T1 = Tr, Q1 = [EI], D1 = [C|D], Ok = true
        ;   Ok = false )
    ),
    (   Ok == false
    ->  Tree = node(world(W, yes), [], [], limit), St = unknown
    ;   include([e(_,_,X,_,_)]>>(\+ t_inert(X)), T1, TAg),
        bw(W, world(W, yes), T1, TAg, Q1, Q1, [], D1, [], Tree0, St),
        Tree0 = node(Hd, L0, Ch, Mk),
        append([Lines, Tr, L0], L1),
        Tree = node(Hd, L1, Ch, Mk) ).

% ext(+NewT, +NewQ, +Rule, +From, ...): add asserted and ?-formulas
ext(NT, NQ, R, From, T, TA, Q, QA, Acc, T2, TA2, Q2, QA2, Acc2) :-
    foldl(add_t(R, From), NT, T-TA-Acc, T2-TA2-Acc1),
    foldl(add_q(R, From), NQ, Q-QA-Acc1, Q2-QA2-Acc2).

add_t(R, From, X, T-TA-Acc, T1-TA1-Acc1) :-
    (   in_t(X, T) -> T1 = T, TA1 = TA, Acc1 = Acc
    ;   line(t, X, R, From, E), T1 = [E|T], append(TA, [E], TA1), Acc1 = [E|Acc] ).
add_q(R, From, X, Q-QA-Acc, Q1-QA1-Acc1) :-
    (   in_q(X, Q) -> Q1 = Q, QA1 = QA, Acc1 = Acc
    ;   line(q, X, R, From, E), Q1 = [E|Q], append(QA, [E], QA1), Acc1 = [E|Acc] ).

atoms_t(T, V) :-
    findall(A, member(e(_,t,at(A),_,_), T), V0), sort(V0, V).

% =========================================================================
% 4. INDEPENDENT EVALUATORS
% =========================================================================

% Classical: m(Domain, TrueAtoms)
b2b_classical_true(mloop(D,As,_,_,_), F) :- !, b2b_classical_true(m(D,As), F).
b2b_classical_true(_, imp(bot,bot)) :- !.
b2b_classical_true(m(_,As), at(A)) :- !, memberchk(A, As).
b2b_classical_true(_, bot) :- !, fail.
b2b_classical_true(M, not(A))   :- !, \+ b2b_classical_true(M, A).
b2b_classical_true(M, and(A,B)) :- !, b2b_classical_true(M, A), b2b_classical_true(M, B).
b2b_classical_true(M, or(A,B))  :- !, ( b2b_classical_true(M, A) -> true ; b2b_classical_true(M, B) ).
b2b_classical_true(M, imp(A,B)) :- !, ( b2b_classical_true(M, A) -> b2b_classical_true(M, B) ; true ).
b2b_classical_true(M, iff(A,B)) :- !,
    ( b2b_classical_true(M, A) -> b2b_classical_true(M, B) ; \+ b2b_classical_true(M, B) ).
b2b_classical_true(M, Q) :- Q = all(_,_,_), !,
    M = m(D,_), forall(member(C, D), (inst(Q, C, I), b2b_classical_true(M, I))).
b2b_classical_true(M, Q) :- Q = ex(_,_,_),
    M = m(D,_), member(C, D), inst(Q, C, I), b2b_classical_true(M, I), !.

% Kripke: k(World, Domain, Atoms, Successors); domains must grow
succ_k(K, K).
succ_k(k(_,_,_,Ks), K) :- member(K1, Ks), succ_k(K1, K).

b2b_forces(_, bot) :- !, fail.
b2b_forces(k(_,_,V,_), at(A)) :- !, memberchk(A, V).
b2b_forces(K, and(A,B)) :- !, b2b_forces(K, A), b2b_forces(K, B).
b2b_forces(K, or(A,B))  :- !, ( b2b_forces(K, A) -> true ; b2b_forces(K, B) ).
b2b_forces(K, imp(A,B)) :- !,
    forall(succ_k(K, U), ( b2b_forces(U, A) -> b2b_forces(U, B) ; true )).
b2b_forces(K, not(A))   :- !, forall(succ_k(K, U), \+ b2b_forces(U, A)).
b2b_forces(K, iff(A,B)) :- !, b2b_forces(K, and(imp(A,B), imp(B,A))).
b2b_forces(K, Q) :- Q = all(_,_,_), !,
    forall(succ_k(K, U), ( U = k(_,D,_,_),
                           forall(member(C, D), (inst(Q, C, I), b2b_forces(U, I))) )).
b2b_forces(K, Q) :- Q = ex(_,_,_),
    K = k(_,D,_,_), member(C, D), inst(Q, C, I), b2b_forces(K, I), !.

kripke_ok(K) :-                        % monotone atoms, growing domains
    forall(( succ_k(K, k(_,D1,V1,Ks)), member(k(_,D2,V2,_), Ks) ),
           ( subset(D1, D2), subset(V1, V2) )).

% =========================================================================
% 5. TEXT OUTPUT (G4+ syntax)
% =========================================================================

to_g4(bot, '#').
to_g4(at(A), A).
to_g4(not(A), '~'(GA)) :- to_g4(A, GA).
to_g4(and(A,B), '&'(GA, GB)) :- to_g4(A, GA), to_g4(B, GB).
to_g4(or(A,B), '|'(GA, GB)) :- to_g4(A, GA), to_g4(B, GB).
to_g4(imp(A,B), '=>'(GA, GB)) :- to_g4(A, GA), to_g4(B, GB).
to_g4(iff(A,B), '<=>'(GA, GB)) :- to_g4(A, GA), to_g4(B, GB).
to_g4(all(N,V,B), '!'(':'([N], GB))) :- copy_term(V-B, N-B1), to_g4(B1, GB).
to_g4(ex(N,V,B), '?'(':'([N], GB))) :- copy_term(V-B, N-B1), to_g4(B1, GB).

g4_text(F, S) :-
    to_g4(F, G),
    with_output_to(string(S), write_term(G, [quoted(true), module(user), spacing(next_argument)])).

kripke_texts([], _, _, []).
kripke_texts([K|Ks], P, I, [S|Ss]) :- kripke_text(K, P, I, S), kripke_texts(Ks, P, I, Ss).

kripke_qtrees([], _, []).
kripke_qtrees([K|Ks], P, [S|Ss]) :- kripke_qtree(K, P, S), kripke_qtrees(Ks, P, Ss).

model_text(mloop(D, As, Fixed, Neg, Added), S) :- !,
    model_text(m(D, As), S0),
    maplist([A,X]>>term_to_atom(A, X), Fixed, FX), atomic_list_concat(FX, ', ', FS),
    maplist([A,X]>>term_to_atom(A, X), Neg, NX), atomic_list_concat(NX, ', ', NS),
    maplist([A,X]>>term_to_atom(A, X), Added, AX), atomic_list_concat(AX, ', ', AS),
    format(string(S), "~w~n    (tree stopped at a loop; true on the branch: {~w}; false on the branch: {~w}; added by the completion: {~w})", [S0, FS, NS, AS]).
model_text(m(D, As), S) :-
    atomic_list_concat(D, ',', DS),
    maplist([A,X]>>term_to_atom(A, X), As, AX), atomic_list_concat(AX, ', ', AS),
    format(string(S), "domain {~w}, true atoms {~w}", [DS, AS]).

kripke_text(K, Prop, Ind, S) :-
    K = k(W, D, V, Ks),
    maplist([A,X]>>term_to_atom(A, X), V, VX), atomic_list_concat(VX, ', ', VS),
    atomic_list_concat(D, ',', DS), sk_name(W, WN),
    (   Prop == true -> format(string(S0), "~*c~w : {~w}~n", [Ind, 32, WN, VS])
    ;   format(string(S0), "~*c~w : domain {~w}, atoms {~w}~n", [Ind, 32, WN, DS, VS]) ),
    I1 is Ind+4,
    kripke_texts(Ks, Prop, I1, Ss),
    atomic_list_concat([S0|Ss], S).

% =========================================================================
% 6. LaTeX OUTPUT (qtree)
% =========================================================================

prec(not(_), 1).  prec(all(_,_,_), 1).  prec(ex(_,_,_), 1).
prec(and(_,_), 2). prec(or(_,_), 3). prec(imp(_,_), 4). prec(iff(_,_), 5).
binop(and, '\\land'). binop(or, '\\lor'). binop(imp, '\\to'). binop(iff, '\\leftrightarrow').

tex(bot, '\\bot') :- !.
tex(at(A), S) :- !, tex_atom(A, S).
tex(not(A), S) :- !, texarg(A, 1, SA), format(atom(S), "\\lnot ~w", [SA]).
tex(all(N,V,B), S) :- !, tex_quant('\\forall', N, V, B, S).
tex(ex(N,V,B), S) :- !, tex_quant('\\exists', N, V, B, S).
tex(X, S) :-
    X =.. [Op, A, B], binop(Op, OS), prec(X, Pr),
    texarg(A, Pr, SA), texarg(B, Pr, SB),
    format(atom(S), "~w ~w ~w", [SA, OS, SB]).

tex_quant(Q, N, V, B, S) :-
    copy_term(V-B, N-B1),
    texarg(B1, 1, SB), tex_name(N, NS),
    format(atom(S), "~w ~w\\, ~w", [Q, NS, SB]).

texarg(A, Pr, S) :-
    tex(A, S0),
    (   prec(A, PA), PA > 1, PA >= Pr -> format(atom(S), "(~w)", [S0]) ; S = S0 ).

tex_atom(A, S) :- atom(A), !, pred_name(A, S).
tex_atom(A, S) :-
    A =.. [P|Args], pred_name(P, PS),
    maplist(tex_name, Args, AS),
    (   forall(member(X, Args), (atom(X), atom_length(X, 1)))
    ->  atomic_list_concat(AS, '', ArgS), format(atom(S), "~w~w", [PS, ArgS])
    ;   atomic_list_concat(AS, ',', ArgS), format(atom(S), "~w(~w)", [PS, ArgS]) ).

pred_name(P, S) :-
    sub_atom(P, 0, 1, _, F), upcase_atom(F, FU), sub_atom(P, 1, _, 0, Rest),
    atom_concat(FU, Rest, S0),
    ( Rest == '' -> S = S0 ; format(atom(S), "\\mathit{~w}", [S0]) ).

tex_name(X, S) :- number(X), !, format(atom(S), "~w", [X]).
tex_name(X, S) :- atom_length(X, 1), !, S = X.
tex_name(X, S) :-
    (   atom_codes(X, [C|Ds]), code_type(C, alpha), Ds \== [], forall(member(D, Ds), code_type(D, digit))
    ->  atom_codes(L, [C]), atom_codes(N, Ds), format(atom(S), "~w_{~w}", [L, N])
    ;   format(atom(S), "\\mathit{~w}", [X]) ).

line_tex(Mode, e(o(K,Id,R,From,NC), Sg, F, Chk, _), S) :-
    tex(F, SF),
    (   Sg \== q -> S1 = SF
    ;   ( prec(F, P), P > 1 ) -> format(atom(S1), "?(~w)", [SF])
    ;   format(atom(S1), "?~w", [SF]) ),
    ( Chk == c -> format(atom(S2), "$~w$\\ \\checkmark", [S1]) ; format(atom(S2), "$~w$", [S1]) ),
    (   NC \== none -> tex_name(NC, CS), format(atom(S3), "~w\\ {\\scriptsize($~w$ new)}", [S2, CS])
    ;   S3 = S2 ),
    (   Mode == commented
    ->  justification(K, R, From, J),
        ( integer(Id) -> format(atom(S), "{\\scriptsize ~w.}\\ ~w~w", [Id, S3, J]) ; S = S3 )
    ;   S = S3 ).

% the rule and the line it was applied to, for the commented output
justification(_, premise, _, '') :- !.
justification(K, R, From, J) :-
    rule_tex(R, RT),
    ( from_entry(From, e(o(_,FId,_,_,_),_,_,_,_)), integer(FId) -> format(atom(FS), " ~w", [FId]) ; FS = '' ),
    ( K == trans -> RT1 = 'transp.' ; RT1 = RT ),
    format(atom(J), "\\ {\\scriptsize [~w~w]}", [RT1, FS]).

rule_tex(dn, '$\\lnot\\lnot$').      rule_tex(and, '$\\land$').
rule_tex(nor, '$\\lnot\\lor$').      rule_tex(nimp, '$\\lnot\\!\\to$').
rule_tex(or, '$\\lor$').               rule_tex(nand, '$\\lnot\\land$').
rule_tex(imp, '$\\to$').               rule_tex(iff, '$\\leftrightarrow$').
rule_tex(niff, '$\\lnot\\!\\leftrightarrow$').
rule_tex(nq, 'NQ').  rule_tex(ei, 'EI').  rule_tex(ui, 'UI').
rule_tex(neg, '$\\lnot$').  rule_tex(iei, 'IEI').  rule_tex(iui, 'IUI').
rule_tex(qand, '?$\\land$').  rule_tex(qor, '?$\\lor$').  rule_tex(qiff, '?$\\leftrightarrow$').
rule_tex(qimp, '?$\\to$').    rule_tex(qneg, '?$\\lnot$').
rule_tex(qui, '?UI').  rule_tex(qei, '?EI').  rule_tex(econ, 'R3').
rule_tex(transport, 'transp.').

% the same names in plain Unicode, for the JSON output
rule_uni(premise, '').  rule_uni(dn, '¬¬').  rule_uni(and, '∧').  rule_uni(nor, '¬∨').
rule_uni(nimp, '¬→').   rule_uni(or, '∨').   rule_uni(nand, '¬∧').  rule_uni(imp, '→').
rule_uni(iff, '↔').     rule_uni(niff, '¬↔').  rule_uni(nq, 'NQ').  rule_uni(ei, 'EI').
rule_uni(ui, 'UI').     rule_uni(neg, '¬').    rule_uni(iei, 'IEI').  rule_uni(iui, 'IUI').
rule_uni(qand, '?∧').   rule_uni(qor, '?∨').   rule_uni(qiff, '?↔').  rule_uni(qimp, '?→').
rule_uni(qneg, '?¬').   rule_uni(qui, '?UI').  rule_uni(qei, '?EI').  rule_uni(econ, 'R3').
rule_uni(transport, 'transport').

visible(e(o(new,_,_,_,_),_,_,_,_)).
visible(e(o(trans,_,_,_,_),_,_,_,U)) :- U == u.   % transported and used here

% A fork with a single prong draws no vertical edge: the new world is
% written right under the block, below its horizontal line.
qtree(Mode, Node, S) :-
    block_text(Mode, Node, Text, Ch),
    format(atom(Lab), "{\\begin{tabular}[t]{c}~w\\end{tabular}}", [Text]),
    (   Ch == [] -> S = Lab
    ;   maplist(qtree(Mode), Ch, Cs), atomic_list_concat(Cs, ' ', CS),
        format(atom(S), "[.~w ~w ]", [Lab, CS]) ).

block_text(Mode, node(H, Ls, Ch, Mk), Text, Rest) :-
    include(visible, Ls, Vis),
    maplist(line_tex(Mode), Vis, Rows0),
    (   Mk == closed -> append(Rows0, ['$\\times$'], Rows)
    ;   Mk = open_loop(Sel, Sk) -> loop_rows(Sel, Sk, LR), append(Rows0, LR, Rows)
    ;   Mk = open(Sel), Sel == sel -> append(Rows0, ['$\\odot$'], Rows)
    ;   Mk = open(_) -> append(Rows0, ['$\\circ$'], Rows)
    ;   Mk == limit -> append(Rows0, ['$\\vdots$'], Rows)
    ;   Rows = Rows0 ),
    atomic_list_concat(Rows, ' \\\\ ', Body),
    (   H = world(W, yes) -> wtex(W, WT), format(atom(Head), "\\hline {\\scriptsize $~w$} \\\\ ", [WT])
    ;   H = world(W, no)  -> wtex(W, WT), format(atom(Head), "{\\scriptsize $~w$} \\\\ ", [WT])
    ;   Head = '' ),
    (   Mk == fork, Ch = [Only]
    ->  block_text(Mode, Only, TOnly, Rest),
        ( Body == '' -> Sep = '' ; Sep = ' \\\\ ' ),
        format(atom(Text), "~w~w~w~w", [Head, Body, Sep, TOnly])
    ;   Rest = Ch,
        ( Body == '' -> B1 = '\\strut' ; B1 = Body ),
        format(atom(Text), "~w~w", [Head, B1]) ).

% the end of a branch stopped at a loop: the instances left out
loop_rows(Sel, Sk, [Note, Mark]) :-
    findall(T, ( member(I-_, Sk), tex(I, T0), format(atom(T), "$~w$", [T0]) ), Ts0),
    ( length(Ts0, N), N > 4 -> length(Ts, 4), append(Ts, _, Ts0), Etc = ', \\dots' ; Ts = Ts0, Etc = '' ),
    atomic_list_concat(Ts, ', ', TS),
    format(atom(Note), "{\\scriptsize loop: UI would only repeat ~w~w}", [TS, Etc]),
    ( Sel == sel -> Mark = '$\\circlearrowleft\\ \\odot$' ; Mark = '$\\circlearrowleft$' ).

qtree_root(Mode, N, S) :- qtree(Mode, N, S0), root_bracket(S0, S).

% line numbers: the visible lines, in reading order (block by block, the
% left branch first); bound once, then shared by LaTeX and JSON
number_tree(T) :- number_tree(T, 1, _).
number_tree(node(_, Ls, Ch, _), N0, N) :-
    include(visible, Ls, Vis),
    foldl([e(o(_,Id,_,_,_),_,_,_,_), I0, I]>>( var(Id) -> Id = I0, I is I0+1 ; I = I0 ), Vis, N0, N1),
    foldl(number_tree, Ch, N1, N).
root_bracket(S0, S) :- ( sub_atom(S0, 0, 2, _, '[.') -> S = S0 ; format(atom(S), "[.~w ]", [S0]) ).

wtex(W, S) :- atom_concat(w, N, W), format(atom(S), "\\mathit{sk}_{~w}", [N]).

% the name shown for a world: sk0, sk1, ... (state of knowledge)
sk_name(W, S) :- ( atom(W), atom_concat(w, N, W) -> atom_concat(sk, N, S) ; S = W ).

set_tex(L, S) :-
    (   L == [] -> S = '\\varnothing'
    ;   atomic_list_concat(L, ', ', S0), format(atom(S), "\\{~w\\}", [S0]) ).

kripke_qtree(k(W, D, V, Ks), Prop, S) :-
    wtex(W, WT), maplist(tex_atom, V, VT), set_tex(VT, VS),
    (   Prop == true -> format(atom(Lab), "{$~w : ~w$}", [WT, VS])
    ;   maplist(tex_name, D, DT), set_tex(DT, DS),
        format(atom(Lab), "{$~w : D = ~w,\\ ~w$}", [WT, DS, VS]) ),
    (   Ks == [] -> S = Lab
    ;   kripke_qtrees(Ks, Prop, Cs), atomic_list_concat(Cs, ' ', CS),
        format(atom(S), "[.~w ~w ]", [Lab, CS]) ).

kripke_order(K, Pairs) :-
    findall(A-B, ( succ_k(K, k(A,_,_,Ks)), member(K1, Ks), succ_k(K1, k(B,_,_,_)) ), Pairs).

% =========================================================================
% 7. THE PIPELINE
% =========================================================================
% Options:
%   latex(false)        no LaTeX source
%   latex(commented)    line numbers and rule justifications in the trees
%   file(Path)          write the LaTeX document to Path
%   order(bell_first)   intuitionistic tree first; the classical tree is
%                       then drawn only if the Bell tree is open
%   also_bell(true)     Bell tree even if the Beth tree is open
%   also_beth(true)     Beth tree even if the Bell tree (drawn first) closes
%   max_constants(N), max_steps(N)

b2b(F) :- b2b(F, []).

b2b(F0, Opts) :-
    b2b_parse(F0, F),
    solve(F, Opts, R),
    report(F, R),
    latex_mode(Opts, Mode),
    (   option(file(File), Opts)
    ->  setup_call_cleanup(open(File, write, Out, [encoding(utf8)]),
                           write_doc(Out, Mode, [F-R]), close(Out)),
        format("LaTeX written to ~w~n", [File])
    ;   option(latex(false), Opts) -> true
    ;   format("~n%%% ---- LaTeX source (qtree) ----~n"),
        write_doc(current_output, Mode, [F-R]) ).

% ------------------------------------------------------------------------
% b2b_prove(+Formula): the command of the SWI-Tinker menu demo, where it is
% called by prove/1.  Both trees, the intuitionistic (Bell) tree first,
% then the classical (Beth) tree: the LaTeX source of the trees (qtree),
% which SWI-Tinker draws below it, then the verdicts and countermodels in
% text (the summary comes last, as in G4+).
b2b_prove(F0) :-
    b2b_parse(F0, F),
    solve(F, [order(bell_first), also_beth(true), also_bell(true)], R),
    console_latex(F, R),
    report(F, R),
    teachers_note.

% teachers_note: the last line of the output in SWI-Tinker (WebAssembly,
% flag emscripten), not in a terminal
teachers_note :-
    (   current_prolog_flag(emscripten, true)
    ->  format("~nTeachers: for the key that draws these proofs, please write to joseph@vidal-rosset.net~n", [])
    ;   true ).

console_latex(F, r(_, Beth, Bell)) :-
    ( first_order(F) -> Prop = false ; Prop = true ),
    format("~n%%% BethToBell trees -- LaTeX source (packages qtree, amssymb).~n", []),
    (   Bell = res(KT, KS, _)
    ->  format("~n% BethToBell: intuitionistic Bell tree~n", []),
        console_tree(KT),
        (   KS = open(K)
        ->  kripke_qtree(K, Prop, MQ0), root_bracket(MQ0, MQ),
            format("~n% BethToBell: Kripke countermodel~n\\Tree ~w~n", [MQ])
        ;   true )
    ;   true ),
    (   Beth = res(BT, _, _)
    ->  format("~n% BethToBell: classical Beth tree~n", []),
        console_tree(BT)
    ;   true ),
    nl.

console_tree(T) :-
    qtree_root(commented, T, Q),
    atom_length(Q, Len),
    (   Len > 60000
    ->  format("% (too large to be printed: ~D characters of qtree source)~n", [Len])
    ;   format("\\Tree ~w~n", [Q]) ).

latex_mode(Opts, Mode) :- ( option(latex(commented), Opts) -> Mode = commented ; Mode = plain ).

% several formulas in one LaTeX document, one section each
b2b_all(Fs, File) :- b2b_all(Fs, File, []).
b2b_all(Fs0, File, Opts) :-
    solve_all(Fs0, Opts, FRs),
    latex_mode(Opts, Mode),
    setup_call_cleanup(open(File, write, Out, [encoding(utf8)]),
                       write_doc(Out, Mode, FRs), close(Out)),
    format("LaTeX written to ~w~n", [File]).

solve_all([], _, []).
solve_all([F0|Fs], Opts, FRs) :-
    (   b2b_parse(F0, F)
    ->  ( solve(F, Opts, R) -> true ; throw(b2b_internal(F0)) ),
        report(F, R), FRs = [F-R|FRs1]
    ;   FRs = FRs1 ),
    solve_all(Fs, Opts, FRs1).

% r(Order, Beth, Bell); Beth, Bell = none | res(Tree, Status, Time)
solve(F, Opts, r(Order, Beth, Bell)) :-
    option(order(Order), Opts, beth_first),
    (   Order == bell_first
    ->  run_bell(F, Opts, Bell),
        (   Bell = res(_, closed, _), \+ option(also_beth(true), Opts)
        ->  Beth = none
        ;   run_beth(F, Opts, Beth) )
    ;   run_beth(F, Opts, Beth),
        (   Beth = res(_, open(_), _), \+ option(also_bell(true), Opts)
        ->  Bell = none
        ;   run_bell(F, Opts, Bell) )
    ).

run_beth(F, Opts, res(T, S, Tm)) :- timed(b2b_beth(F, Opts, T, S), Tm), number_tree(T).
run_bell(F, Opts, res(T, S, Tm)) :- timed(b2b_bell(F, Opts, T, S), Tm), number_tree(T).

% time/1 writes on user_error, which web pages do not always show:
% measure directly (CPU, wall clock, inferences).
timed(G, t(Cpu, Wall, Inf)) :-
    statistics(cputime, C0), statistics(inferences, I0), get_time(W0),
    once(G),
    statistics(cputime, C1), statistics(inferences, I1), get_time(W1),
    Cpu is (C1-C0)*1000, Wall is (W1-W0)*1000, Inf is I1-I0.

% ------------------------------- text report ------------------------------

report(F, r(Order, Beth, Bell)) :-
    g4_text(F, FS),
    format("~nFormula: ~w~n", [FS]),
    (   Order == bell_first
    ->  report_bell(F, Bell, Beth), report_beth(F, Beth, Bell)
    ;   report_beth(F, Beth, Bell), report_bell(F, Bell, Beth) ).

report_beth(_, none, res(_, closed, _)) :- !,
    format("Classical: valid, since intuitionistically valid (no Beth tree drawn).~n").
report_beth(_, none, _) :- !.
report_beth(F, res(_, BS, Tb), _) :-
    (   BS == closed
    ->  format("Classical (Beth tree): closed -- classically valid.~n")
    ;   BS = open(M)
    ->  model_text(M, MS),
        ( b2b_classical_true(M, F) -> Chk = "CHECK FAILED" ; Chk = "checked" ),
        format("Classical (Beth tree): open -- not classically valid, hence not intuitionistically valid.~n"),
        format("  Countermodel (~w): ~w~n", [Chk, MS])
    ;   format("Classical (Beth tree): limit reached -- no classical verdict.~n") ),
    time_line('Beth', Tb).

report_bell(_, none, _) :- !.
report_bell(F, res(_, KS, Tk), Beth) :-
    ( first_order(F) -> Prop = false ; Prop = true ),
    (   KS == closed
    ->  format("Intuitionistic (Bell tree): closed -- intuitionistically valid.~n")
    ;   KS = open(K)
    ->  ( \+ b2b_forces(K, F), kripke_ok(K) -> Chk2 = "checked" ; Chk2 = "CHECK FAILED" ),
        format("Intuitionistic (Bell tree): open -- not intuitionistically valid.~n"),
        format("  Kripke countermodel (~w):~n", [Chk2]),
        kripke_text(K, Prop, 4, KT), format("~w", [KT])
    ;   Beth = res(_, open(_), _)
    ->  format("Intuitionistic (Bell tree): limit reached -- but not intuitionistically valid, since not classically valid (see the Beth tree).~n")
    ;   format("Intuitionistic (Bell tree): limit reached -- undetermined.~n") ),
    time_line('Bell', Tk).

time_line(Name, t(Cpu, Wall, Inf)) :-
    format("  Time (~w): ~1f ms CPU, ~1f ms wall, ~D inferences~n", [Name, Cpu, Wall, Inf]).

% ------------------------------ LaTeX document ----------------------------

write_doc(O, Mode, FRs) :-
    format(O, "\\documentclass[11pt]{article}~n", []),
    format(O, "\\usepackage[T1]{fontenc}~n\\usepackage[utf8]{inputenc}~n", []),
    format(O, "\\usepackage{amsmath,amssymb,qtree,adjustbox}~n\\usepackage[margin=2cm]{geometry}~n", []),
    format(O, "\\qtreecenterfalse~n\\setlength{\\parindent}{0pt}~n\\begin{document}~n~n", []),
    forall(nth1(I, FRs, F-R),
           ( ( I > 1 -> format(O, "\\clearpage~n", []) ; true ),
             write_body(O, Mode, F, R) )),
    format(O, "~n\\end{document}~n", []).

write_body(O, Mode, F, r(Order, Beth, Bell)) :-
    tex(F, FT),
    format(O, "\\section*{BethToBell: $~w$}~n~n", [FT]),
    (   Mode == commented
    ->  format(O, "{\\small Lines are numbered; each line ends with the rule that wrote it and the number of the line it comes from. ", []),
        format(O, "Classical rules: UI, NQ, EI (Bell, DeVidi \\& Solomon, \\emph{Logical Options}, rules 2.1--2.3); ", []),
        format(O, "intuitionistic rules: IUI, IEI, ?EI, ?UI (rules 5.1--5.4); R3: the economy rule of this program; ", []),
        format(O, "transp.: a formula transported into a new state of knowledge.}~n~n", [])
    ;   true ),
    (   Order == bell_first
    ->  body_bell(O, Mode, F, Bell, 1), body_beth(O, Mode, F, Beth, Bell, 2)
    ;   body_beth(O, Mode, F, Beth, Bell, 1), body_bell(O, Mode, F, Bell, 2) ).

body_beth(O, _, F, none, res(_, closed, _), _) :- !,
    tex(F, FT),
    format(O, "Since $~w$ is intuitionistically valid, it is classically valid: no Beth tree is needed.~n~n", [FT]).
body_beth(_, _, _, none, _, _) :- !.
body_beth(O, Mode, F, res(BT, BS, _), _, N) :-
    tex(F, FT),
    ( first_order(F) -> Prop = false ; Prop = true ),
    format(O, "\\subsection*{~w. Classical Beth tree}~n~n", [N]),
    tree_out(O, Mode, BT),
    (   BS == closed
    ->  format(O, "All branches are closed: $~w$ is classically valid.~n~n", [FT])
    ;   BS = open(M)
    ->  format(O, "The branch marked $\\odot$ is open and finished: $~w$ is not classically valid, ", [FT]),
        format(O, "hence not intuitionistically valid.~n~n", []),
        format(O, "\\textbf{Classical countermodel} read on that branch ", []),
        (   Prop == true
        ->  format(O, "(asserted atoms true, all other atoms false):~n", []),
            consts_atoms(F, Ps),
            M = m(_, As),
            findall(X, ( member(P, Ps), tex_atom(P, PT),
                         ( memberchk(P, As) -> V = 1 ; V = 0 ),
                         format(atom(X), "~w \\mapsto ~w", [PT, V]) ), Xs),
            atomic_list_concat(Xs, ', \\quad ', XS),
            format(O, "\\[ ~w \\]~n", [XS])
        ;   M = mloop(D, _, Fixed, Neg, Added)
        ->  format(O, "(the tree is stopped at the loop $\\circlearrowleft$: applying UI to the names introduced by EI would only repeat lines already written, with new names, for ever; ", []),
            format(O, "the domain is the set of names on the path; the atoms asserted on it are true, those denied on it are false, and the atoms it leaves open are completed by a search):~n", []),
            maplist(tex_name, D, DT), set_tex(DT, DS),
            maplist(tex_atom, Fixed, FxT), set_tex(FxT, FS),
            maplist(tex_atom, Neg, NgT), set_tex(NgT, NS),
            maplist(tex_atom, Added, AT), set_tex(AT, AS),
            format(O, "\\[ D = ~w, \\qquad \\text{true on the branch: } ~w, \\qquad \\text{false on the branch: } ~w, \\qquad \\text{added: } ~w \\]~n", [DS, FS, NS, AS]),
            format(O, "All other atoms are false.~n", [])
        ;   format(O, "(the domain is the set of names on the path; the true atoms are those asserted on it):~n", []),
            M = m(D, As), maplist(tex_name, D, DT), set_tex(DT, DS),
            maplist(tex_atom, As, AT), set_tex(AT, AS),
            format(O, "\\[ D = ~w, \\qquad \\text{true: } ~w \\]~n", [DS, AS]) ),
        (   \+ b2b_classical_true(M, F)
        ->  format(O, "Check: the formula is false in this model. ", [])
        ;   format(O, "\\textbf{CHECK FAILED}: the formula is true in this model. ", []) ),
        format(O, "A classical model is also a one-world Kripke model.~n~n", [])
    ;   format(O, "The resource limit was reached ($\\vdots$): no classical verdict.~n~n", []) ).

body_bell(_, _, _, none, _) :- !.
body_bell(O, Mode, F, res(KT, KS, _), N) :-
    tex(F, FT),
    ( first_order(F) -> Prop = false ; Prop = true ),
    format(O, "\\subsection*{~w. Intuitionistic Bell tree}~n~n", [N]),
    tree_out(O, Mode, KT),
    format(O, "{\\small Each horizontal line opens a new state of knowledge ($\\mathit{sk}_1$, $\\mathit{sk}_2$, \\dots, named below the line); ", []),
    format(O, "asserted formulas are transported into it (only those used there are written), ", []),
    format(O, "and only ?-formulas are ticked: asserted formulas stay active in the later states. ", []),
    format(O, "In a fork, one closed prong closes the branch.}~n~n", []),
    (   KS == closed
    ->  format(O, "The tree is closed: $~w$ is intuitionistically valid.~n~n", [FT])
    ;   KS = open(K)
    ->  format(O, "The tree has an open finished branch: $~w$ is not intuitionistically valid.~n~n", [FT]),
        format(O, "\\textbf{Kripke countermodel} read on the tree: in each state of knowledge, an open branch ", []),
        format(O, "(leaves marked $\\odot$); at each fork, \\emph{all} the prongs. ", []),
        format(O, "A state of knowledge forces the atoms asserted in it, transported ones included", []),
        ( Prop == true -> format(O, ".~n~n", []) ; format(O, "; its domain is the set of names available in it.~n~n", []) ),
        kripke_qtree(K, Prop, MQ0), root_bracket(MQ0, MQ),
        format(O, "\\begin{center}~n\\Tree ~w~n\\end{center}~n~n", [MQ]),
        kripke_order(K, Ord),
        (   Ord == [] -> true
        ;   maplist([A-B, S]>>(wtex(A, AT2), wtex(B, BT2), format(atom(S), "~w \\leq ~w", [AT2, BT2])), Ord, OS),
            atomic_list_concat(OS, ', \\quad ', OT),
            format(O, "Order (besides reflexivity): $~w$.~n~n", [OT]) ),
        K = k(W0,_,_,_), wtex(W0, W0T),
        (   \+ b2b_forces(K, F), kripke_ok(K)
        ->  format(O, "Check: $~w \\nVdash ~w$.~n~n", [W0T, FT])
        ;   format(O, "\\textbf{CHECK FAILED}.~n~n", []) )
    ;   format(O, "The resource limit was reached ($\\vdots$): no intuitionistic verdict.~n~n", []) ).

% A tree that reached the resource limit can be far too large for TeX
% (and of no use to a reader): beyond 60000 characters it is not printed.
tree_out(O, Mode, T) :-
    qtree_root(Mode, T, Q),
    atom_length(Q, Len),
    (   Len > 60000
    ->  format(O, "{\\small (The tree is too large to be printed here: ~D characters of qtree source.)}~n~n", [Len])
    ;   format(O, "\\begin{adjustbox}{max width=\\linewidth,center}~n\\Tree ~w~n\\end{adjustbox}~n~n", [Q]) ).

consts_atoms(F, Ps) :- findall(P, sub_at(F, P), Ps0), sort(Ps0, Ps).
sub_at(at(A), A).
sub_at(F, A) :- compound(F), F =.. [Op|As], memberchk(Op, [not,and,or,imp,iff]),
    member(X, As), sub_at(X, A).

% =========================================================================
% 8. JSON OUTPUT (for the web page)
% =========================================================================
% b2b_json(+Formula, +Options, -JSON) and b2b_json_text(+Text, +Options,
% -JSON): the same trees and models as the LaTeX output, as a JSON string.
% Formulas are written in Unicode, in the notation of Logical Options.

% entry point of the web page: the formula and the options as text
b2b_web(Text, OptsText, JSON) :-
    catch(term_string(Opts, OptsText), _, Opts = []),
    b2b_json_text(Text, Opts, JSON).

b2b_json_text(Text, Opts, JSON) :-
    catch(term_string(F, Text, [module(user)]), E, true),
    (   nonvar(E)
    ->  message_to_codes(E, Msg),
        json_string(obj([error-str(Msg)]), JSON)
    ;   b2b_json(F, Opts, JSON) ).

message_to_codes(E, Msg) :-
    (   E = error(syntax_error(S), _) -> format(string(Msg), "syntax error: ~w", [S])
    ;   format(string(Msg), "~w", [E]) ).

b2b_json(F0, Opts, JSON) :-
    catch(parse(F0, [], F), b2b_error(Err), true),
    (   var(Err)
    ->  solve(F, Opts, r(Order, Beth, Bell)),
        uni(F, FU), g4_text(F, FS),
        ( first_order(F) -> FO = true ; FO = false ),
        beth_json(F, Beth, Bell, BJ),
        bell_json(F, Bell, KJ),
        latex_mode(Opts, Mode),
        with_output_to(string(LaTeX), write_doc(current_output, Mode, [F-r(Order, Beth, Bell)])),
        J = obj([ formula-str(FU), ascii-str(FS), first_order-bool(FO),
                  order-str(Order), beth-BJ, bell-KJ, latex-str(LaTeX) ])
    ;   J = obj([error-str(Err)]) ),
    json_string(J, JSON).

beth_json(_, none, res(_, closed, _), obj([skipped-str('intuitionistically valid, hence classically valid')])) :- !.
beth_json(_, none, _, null) :- !.
beth_json(F, res(T, S, Tm), _, obj([status-str(SS), tree-TJ, model-MJ, check-bool(C), time-TmJ])) :-
    tree_json(T, TJ), time_json(Tm, TmJ),
    (   S = open(M)
    ->  SS = open,
        ( M = m(D, As) -> Fixed = As, Neg = [], Added = [], Loop = false ; M = mloop(D, As, Fixed, Neg, Added), Loop = true ),
        maplist([A, str(U)]>>uni_atom(A, U), As, AJ),
        maplist([A, str(U)]>>uni_atom(A, U), Fixed, FJ),
        maplist([A, str(U)]>>uni_atom(A, U), Added, XJ),
        maplist([A, str(U)]>>uni_atom(A, U), Neg, NJ),
        maplist([X, str(X)]>>true, D, DJ),
        MJ = obj([domain-arr(DJ), true-arr(AJ), fixed-arr(FJ), denied-arr(NJ), added-arr(XJ), loop-bool(Loop)]),
        ( b2b_classical_true(M, F) -> C = false ; C = true )
    ;   ( S == closed -> SS = closed ; SS = unknown ), MJ = null, C = true ).

bell_json(_, none, null) :- !.
bell_json(F, res(T, S, Tm), obj([status-str(SS), tree-TJ, model-MJ, check-bool(C), time-TmJ])) :-
    tree_json(T, TJ), time_json(Tm, TmJ),
    (   S = open(K)
    ->  SS = open, kripke_json(K, MJ),
        ( \+ b2b_forces(K, F), kripke_ok(K) -> C = true ; C = false )
    ;   ( S == closed -> SS = closed ; SS = unknown ), MJ = null, C = true ).

kripke_json(k(W0, D, V, Ks), obj([name-str(W), domain-arr(DJ), atoms-arr(VJ), children-arr(KJ)])) :-
    sk_name(W0, W),
    maplist([X, str(X)]>>true, D, DJ),
    maplist([A, str(U)]>>uni_atom(A, U), V, VJ),
    maplist(kripke_json, Ks, KJ).

time_json(t(Cpu, Wall, Inf), obj([cpu_ms-num(Cpu), wall_ms-num(Wall), inferences-num(Inf)])).

tree_json(node(H, Ls, Ch, Mk), obj([world-WJ, line-bool(Line), lines-arr(LJ), mark-str(MS), loop-arr(SkJ), children-arr(CJ)])) :-
    (   H = world(W, L) -> WJ = str(W), ( L == yes -> Line = true ; Line = false )
    ;   WJ = null, Line = false ),
    include(visible, Ls, Vis),
    maplist(line_json, Vis, LJ),
    (   Mk = open(Sel) -> ( Sel == sel -> MS = chosen ; MS = open ), SkJ = []
    ;   Mk = open_loop(Sel, Sk) -> ( Sel == sel -> MS = loop_chosen ; MS = loop ),
        findall(str(U), ( member(I-_, Sk), uni(I, U) ), SkJ)
    ;   MS = Mk, SkJ = [] ),
    maplist(tree_json, Ch, CJ).

line_json(e(o(K,Id,R,From,NC), Sg, F, Chk, _),
          obj([n-NJ, f-str(FU), q-bool(Q), chk-bool(C), new-NewJ, rule-str(RU), from-FromJ, trans-bool(Tr)])) :-
    uni(F, FU0),
    ( Sg == q -> Q = true, q_uni(F, FU0, FU) ; Q = false, FU = FU0 ),
    ( Chk == c -> C = true ; C = false ),
    ( integer(Id) -> NJ = num(Id) ; NJ = null ),
    ( NC == none -> NewJ = null ; NewJ = str(NC) ),
    rule_uni(R, RU),
    ( from_entry(From, e(o(_,FId,_,_,_),_,_,_,_)), integer(FId) -> FromJ = num(FId) ; FromJ = null ),
    ( K == trans -> Tr = true ; Tr = false ).

q_uni(F, U, Q) :-
    ( prec(F, P), P > 1 -> format(atom(Q), "?(~w)", [U]) ; format(atom(Q), "?~w", [U]) ).

% --- formulas in Unicode: ¬ ∧ ∨ → ↔ ⊥ ∀x ∃x, Fa, Rab, P(a,c1)
uni(bot, '⊥') :- !.
uni(at(A), S) :- !, uni_atom(A, S).
uni(not(A), S) :- !, uniarg(A, 1, SA), atom_concat('¬', SA, S).
uni(all(N,V,B), S) :- !, uni_quant('∀', N, V, B, S).
uni(ex(N,V,B), S) :- !, uni_quant('∃', N, V, B, S).
uni(X, S) :-
    X =.. [Op, A, B], uniop(Op, OS), prec(X, Pr),
    uniarg(A, Pr, SA), uniarg(B, Pr, SB),
    format(atom(S), "~w ~w ~w", [SA, OS, SB]).

uniop(and, '∧'). uniop(or, '∨'). uniop(imp, '→'). uniop(iff, '↔').

uni_quant(Q, N, V, B, S) :-
    copy_term(V-B, N-B1), uniarg(B1, 1, SB),
    format(atom(S), "~w~w~w", [Q, N, SB]).

uniarg(A, Pr, S) :-
    uni(A, S0),
    ( prec(A, PA), PA > 1, PA >= Pr -> format(atom(S), "(~w)", [S0]) ; S = S0 ).

uni_atom(A, S) :- atom(A), !, upcase_first(A, S).
uni_atom(A, S) :-
    A =.. [P|Args], upcase_first(P, PS),
    (   forall(member(X, Args), (atom(X), atom_length(X, 1)))
    ->  atomic_list_concat(Args, '', ArgS), atom_concat(PS, ArgS, S)
    ;   atomic_list_concat(Args, ',', ArgS), format(atom(S), "~w(~w)", [PS, ArgS]) ).

upcase_first(P, S) :-
    sub_atom(P, 0, 1, _, F), upcase_atom(F, FU), sub_atom(P, 1, _, 0, Rest),
    atom_concat(FU, Rest, S).

% --- a small JSON writer (no library needed, also in WASM)
json_string(J, S) :- with_output_to(string(S), json_out(J)).

json_out(null) :- write(null).
json_out(bool(B)) :- write(B).
json_out(num(N)) :- ( integer(N) -> write(N) ; format("~4f", [N]) ).
json_out(str(X)) :- json_str(X).
json_out(arr(L)) :- write('['), json_seq(L), write(']').
json_out(obj(KVs)) :-
    write('{'),
    foldl([K-V, I0, I]>>( ( I0 > 0 -> write(',') ; true ),
                          json_str(K), write(':'), json_out(V), I is I0+1 ), KVs, 0, _),
    write('}').

json_seq(L) :-
    foldl([V, I0, I]>>( ( I0 > 0 -> write(',') ; true ), json_out(V), I is I0+1 ), L, 0, _).

json_str(X) :-
    ( string(X) -> S = X ; atom_string(X, S) ),
    string_codes(S, Cs),
    write('"'), maplist(json_char, Cs), write('"').

json_char(0'") :- !, write('\\"').
json_char(0'\\) :- !, write('\\\\').
json_char(0'\n) :- !, write('\\n').
json_char(C) :- C < 32, !, format("\\u~|~`0t~16r~4+", [C]).
json_char(C) :- char_code(Ch, C), put_char(Ch).

% ------------------------------------ help --------------------------------

b2b_help :-
    nl,
    write('*****************************************************************'), nl,
    write('*                  BethToBell  (Beth -> Bell trees)              *'), nl,
    write('*****************************************************************'), nl,
    write('## MAIN COMMANDS'), nl,
    write('  b2b_prove(Formula).           - both trees (Bell, then Beth), LaTeX;'), nl,
    write('                                  called by prove/1 in the SWI-Tinker demo'), nl,
    write('  b2b(Formula).                 - verdicts, countermodels, timings, LaTeX'), nl,
    write('  b2b(Formula, Options).        - same, with options:'), nl,
    write('      latex(false)                no LaTeX source'), nl,
    write('      latex(commented)            line numbers and rules in the trees'), nl,
    write('      file(Path)                  write the LaTeX document to Path'), nl,
    write('      order(bell_first)           intuitionistic tree first'), nl,
    write('      also_bell(true)             Bell tree even if not classically valid'), nl,
    write('      also_beth(true)             Beth tree even if intuitionistically valid'), nl,
    write('      max_constants(N)            names per branch or state (default 6)'), nl,
    write('      max_steps(N)                tree steps (default 200000)'), nl,
    write('  b2b_all([F1,F2,...], Path).   - one LaTeX document for several formulas'), nl,
    write('## SYNTAX (as in G4+)'), nl,
    write('  ~ A , (A & B) , (A | B) , (A => B) , (A <=> B) , # , ![x]:A , ?[x]:A'), nl,
    write('  bound variables are lowercase atoms (x, y, ...), as in G4+'), nl,
    write('## EXAMPLES'), nl,
    write('  b2b(~ ~ p => p).'), nl,
    write('  b2b(![x]:(p | q(x)) => (p | ![x]:q(x))).     % constant domains'), nl,
    write('  b2b(?[y]:(d(y) => ![x]:d(x))).              % drinker'), nl,
    write('## READING THE TREES'), nl,
    write('  Beth: unsigned tree from ~F.  Bell: ?A = A not asserted;'), nl,
    write('  a horizontal line opens a new state of knowledge (sk1, sk2, ...);'), nl,
    write('  only ?-formulas are ticked; x closed, o open, (.) open'), nl,
    write('  branch used for the countermodel; dots: resource limit.'), nl,
    write('  Rules: Bell, DeVidi & Solomon, Logical Options (2001).'), nl.

% -------------------------------------------------------------------------
% SWI-Tinker demo (examples/bethtobell.pl = b2b/bethtobell.pl + these lines,
% written by nkt/tinker/deploy-composer.sh).
% prove(Formula) gives both trees, the intuitionistic (Bell) tree first,
% then the classical (Beth) tree: their LaTeX source, which SWI-Tinker
% draws, then the verdicts.  It redefines prove/1 of G4+, loaded at start,
% and SWI-Prolog says so ("Redefined static procedure prove/1"): reload
% the page to get G4+ back.
% -------------------------------------------------------------------------
user:prove(F) :- bethtobell:b2b_prove(F).

