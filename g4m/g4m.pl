:- encoding(utf8).
/*  G4m -- G4+ for modal logic: a labelled G4 prover for modal logics

    G4m belongs to the family of G4+ (g4mic_nanocop.pl), the prover for
    minimal, intuitionistic and classical first-order logic in Dyckhoff's
    contraction-free calculus G4: same three levels, same rule names for
    the propositional rules (Ax., L0→, L∧→, L∨→, L→→, R→, ...), same
    layout of its report (level, SZS status, "Sequent Calculus Proof" in
    bussproofs). What is new is modal: labels (worlds), the modal rules
    L□, R□, L◇, R◇ of labelled sequent calculi (Negri, Simpson), the left
    rules L□→ and L◇→ (Iemhoff's construction), and the frame conditions.
    In SWI-Tinker it is loaded beside nkt (prover_loader.pl), and nkm
    shows its proof between the countermodel tree and the natural
    deduction.

    Design: doc/g4-modal-design.org. Three levels, as in G4+:

    minimal, intuitionistic
        Simpson's labelled sequent calculus for intuitionistic modal logic
        (thesis, Edinburgh 1994, section 7.2), single-conclusion sequents
        G ; Gamma |- x:A, with the left implication rule split by the
        antecedent as in Dyckhoff's G4ip, at the label of the implication,
        and the modal cases L□→, L◇→ read from Iemhoff's construction
        ("The G4i analogue of a G3i sequent calculus", 2022). Minimal
        logic: no ⊥L, ⊥ is an atom.
    classical
        Negri's G3K (JPL 2005) with multi-succedent sequents.

    Frame conditions: refl, sym, trans, eucl are Horn, and are a closure
    of the graph G (Simpson's T_H-Cl(G)), consulted by □L and ◇R;
    seriality (ser) is a rule that adds a fresh successor.

    Search: invertible rules eagerly; the other rules under a budget,
    increased by iterative deepening. A failure within the largest
    budget is "undetermined" unless the search was exhaustive.
    Every proof found is checked by an independent checker.

    Comparison with nkm: doc/g4m-vs-nkm.org. Tests: nkt/tests/test_g4m.pl.
*/

:- module(g4m, [ g4m/1, g4m/2, g4m/3,
                 g4m_parse/3, g4m_prove/5, g4m_check/2,
                 g4m_section/5, g4m_from_nkt/4,
                 g4m_size/2, g4m_latex/2, g4m_text/1 ]).

:- use_module(library(lists)).
:- use_module(library(apply)).
:- use_module(library(ordsets)).
:- use_module(library(option)).

% =========================================================================
% 1. SYNTAX
% =========================================================================
% Formulas: at(P), bot, and(A,B), or(A,B), imp(A,B), box(A), dia(A).
% ¬A is imp(A, bot); A ↔ B is and(imp(A,B), imp(B,A)).
% Labelled formula lf(X, A); relational atom r(X, Y).

g4m_parse(Text, Prems, Goal) :-
    string_chars(Text, Cs),
    tokens(Cs, Ts),
    (   phrase(sequent(Prems, Goal), Ts) -> true
    ;   throw(error(syntax_error(g4m_sequent), Text))
    ).

tokens([], []).
tokens([C|Cs], Ts) :- char_type(C, space), !, tokens(Cs, Ts).
tokens(['|','-'|Cs], [turn|Ts]) :- !, tokens(Cs, Ts).
tokens(['⊢'|Cs], [turn|Ts]) :- !, tokens(Cs, Ts).
tokens(['<','=','>'|Cs], [iff|Ts]) :- !, tokens(Cs, Ts).
tokens(['↔'|Cs], [iff|Ts]) :- !, tokens(Cs, Ts).
tokens(['=','>'|Cs], [imp|Ts]) :- !, tokens(Cs, Ts).
tokens(['-','>'|Cs], [imp|Ts]) :- !, tokens(Cs, Ts).
tokens(['→'|Cs], [imp|Ts]) :- !, tokens(Cs, Ts).
tokens(['⊃'|Cs], [imp|Ts]) :- !, tokens(Cs, Ts).
tokens(['¬'|Cs], [neg|Ts]) :- !, tokens(Cs, Ts).
tokens(['~'|Cs], [neg|Ts]) :- !, tokens(Cs, Ts).
tokens(['∧'|Cs], [and|Ts]) :- !, tokens(Cs, Ts).
tokens(['&'|Cs], [and|Ts]) :- !, tokens(Cs, Ts).
tokens(['∨'|Cs], [or|Ts]) :- !, tokens(Cs, Ts).
tokens(['|'|Cs], [or|Ts]) :- !, tokens(Cs, Ts).
tokens(['⊥'|Cs], [bot|Ts]) :- !, tokens(Cs, Ts).
tokens(['#'|Cs], [bot|Ts]) :- !, tokens(Cs, Ts).
tokens(['□'|Cs], [box|Ts]) :- !, tokens(Cs, Ts).
tokens(['[',']'|Cs], [box|Ts]) :- !, tokens(Cs, Ts).
tokens(['◇'|Cs], [dia|Ts]) :- !, tokens(Cs, Ts).
tokens(['◊'|Cs], [dia|Ts]) :- !, tokens(Cs, Ts).
tokens(['<','>'|Cs], [dia|Ts]) :- !, tokens(Cs, Ts).
tokens(['('|Cs], [lp|Ts]) :- !, tokens(Cs, Ts).
tokens([')'|Cs], [rp|Ts]) :- !, tokens(Cs, Ts).
tokens([','|Cs], [comma|Ts]) :- !, tokens(Cs, Ts).
tokens([':'|Cs], [colon|Ts]) :- !, tokens(Cs, Ts).
tokens([C|Cs], [id(A)|Ts]) :-
    ( char_type(C, alnum) ; C == '_' ), !,
    ident(Cs, Rest, More), atom_chars(A, [C|More]),
    tokens(Rest, Ts).

ident([C|Cs], Rest, [C|More]) :- ( char_type(C, alnum) ; C == '_' ; C == '\'' ), !, ident(Cs, Rest, More).
ident(Cs, Cs, []).

sequent(Ps, G) --> items(Ps), [turn], !, item(G).
sequent([], G) --> item(G).

items([I|Is]) --> item(I), ( [comma] -> items(Is) ; { Is = [] } ).
items([]) --> [].

item(r(X, Y)) --> [id(X), id('R'), id(Y)], !.
item(lf(X, A)) --> [id(X), colon], !, form(A).
item(lf(w, A)) --> form(A).

form(F) --> imp_f(A), ( [iff] -> form(B), { F = and(imp(A, B), imp(B, A)) } ; { F = A } ).
imp_f(F) --> or_f(A), ( [imp] -> imp_f(B), { F = imp(A, B) } ; { F = A } ).
or_f(F) --> and_f(A), or_rest(A, F).
or_rest(A, F) --> [or], !, and_f(B), or_rest(or(A, B), F).
or_rest(A, A) --> [].
and_f(F) --> unary(A), and_rest(A, F).
and_rest(A, F) --> [and], !, unary(B), and_rest(and(A, B), F).
and_rest(A, A) --> [].
unary(imp(A, bot)) --> [neg], !, unary(A).
unary(box(A)) --> [box], !, unary(A).
unary(dia(A)) --> [dia], !, unary(A).
unary(bot) --> [bot], !.
unary(A) --> [lp], !, form(A), [rp].
unary(at(P)) --> [id(P)].

% =========================================================================
% 2. FRAMES
% =========================================================================
% Systems by name, as in nkm.

system(k,    []).
system(d,    [ser]).
system(t,    [refl]).
system(b,    [refl, sym]).
system(kb,   [sym]).
system(k4,   [trans]).
system(s4,   [refl, trans]).
system(s5,   [refl, sym, trans]).
system(k5,   [eucl]).
system(kd45, [ser, trans, eucl]).

frame(Sys, F) :- atom(Sys), system(Sys, F), !.
frame(ser_r, [ser]) :- !.                        % nkt's name for D's rule
frame(X, [X]) :- atom(X), memberchk(X, [ser, refl, sym, trans, eucl]), !.
frame(L, F) :- is_list(L), foldl([X, A0, A]>>( frame(X, Fx) -> union(A0, Fx, A) ; A = A0 ), L, [], F).

% closure(+Frame, +Labels, +G, -Cl): the Horn closure of the graph G
closure(F, Ls, G, Cl) :-
    (   memberchk(refl, F) -> findall(r(X, X), member(X, Ls), Rf), append(G, Rf, G1) ; G1 = G ),
    sort(G1, G2),
    close_(F, G2, Cl).

close_(F, G, Cl) :-
    findall(A, ( step(F, G, A), \+ ord_memberchk(A, G) ), New0),
    sort(New0, New),
    (   New == [] -> Cl = G ; ord_union(G, New, G1), close_(F, G1, Cl) ).

step(F, G, r(X, Z)) :- memberchk(trans, F), member(r(X, Y), G), member(r(Y, Z), G).
step(F, G, r(Y, X)) :- memberchk(sym, F), member(r(X, Y), G).
step(F, G, r(Y, Z)) :- memberchk(eucl, F), member(r(X, Y), G), member(r(X, Z), G).

acc(F, Ls, G, X, Y) :- closure(F, Ls, G, Cl), member(r(X, Y), Cl).

labels(G, Gam, Extra, Ls) :-
    findall(L, ( member(r(A, B), G), ( L = A ; L = B ) ), L1),
    findall(L, member(lf(L, _), Gam), L2),
    append([L1, L2, Extra], L3), sort(L3, Ls).

% fresh worlds named as in nkt (s, t, u, ...), so that the sequent proof
% and the natural deduction of nkm use the same names
fresh(Ls, Y) :-
    (   member(Y, [s, t, u, v, w, y, z, s1, t1, u1, v1, w1, s2, t2, u2, v2, w2,
                   s3, t3, u3, v3, w3, s4, t4, u4, v4, w4]),
        \+ memberchk(Y, Ls)
    ->  true
    ;   between(5, inf, I), atom_concat(s, I, Y), \+ memberchk(Y, Ls)
    ), !.

% =========================================================================
% 3. INTUITIONISTIC AND MINIMAL LEVELS
% =========================================================================
% iprove(+Lvl, +F, +G, +Gam, +Goal, +Budget, -Proof)
% Gam is an ordered set; Proof is n(Rule, seq(G, Gam, Goal), Subproofs).

% H: the □L steps (x, y, A) already made on the branch (one per pair, as
% in Negri's Corollary 6.5)
iprove(Lvl, F, G, Gam, Goal, B, P) :- iprove(Lvl, F, G, Gam, Goal, B, [], P).

iprove(Lvl, F, G, Gam, Goal, B, H, n(R, seq(G, Gam, Goal), Ps)) :-
    (   iaxiom(Lvl, Gam, Goal, R) -> Ps = []
    ;   iinv(Lvl, F, G, Gam, Goal, R, Prems)
    ->  iprems(Lvl, F, Prems, B, H, Ps)
    ;   B > 0, B1 is B - 1,
        ichoice(Lvl, F, G, Gam, Goal, H, R, Prems),
        ( R = boxL(X, Y, A) -> H1 = [b(X, Y, A)|H] ; H1 = H ),
        iprems(Lvl, F, Prems, B1, H1, Ps)
    ).

iprems(_, _, [], _, _, []).
iprems(Lvl, F, [s(G, Gam, Goal)|Ss], B, H, [P|Ps]) :-
    iprove(Lvl, F, G, Gam, Goal, B, H, P),
    iprems(Lvl, F, Ss, B, H, Ps).

iaxiom(_, Gam, Goal, ax) :- ord_memberchk(Goal, Gam).
iaxiom(Lvl, Gam, _, botL) :- Lvl \== minimal, member(lf(_, bot), Gam).

add(Gam, Fs, Gam1) :- sort(Fs, S), ord_union(Gam, S, Gam1).
rep(Gam, Old, Fs, Gam1) :- ord_del_element(Gam, Old, G0), add(G0, Fs, Gam1).

atom_f(at(_)).
atomic_in(minimal, bot).

% invertible rules, applied eagerly (the first that applies)
iinv(_, _, G, Gam, Z, andL, [s(G, Gam1, Z)]) :-
    member(lf(X, and(A, B)), Gam), !, rep(Gam, lf(X, and(A, B)), [lf(X, A), lf(X, B)], Gam1).
iinv(_, _, G, Gam, Z, orL, [s(G, G1, Z), s(G, G2, Z)]) :-
    member(lf(X, or(A, B)), Gam), !,
    rep(Gam, lf(X, or(A, B)), [lf(X, A)], G1), rep(Gam, lf(X, or(A, B)), [lf(X, B)], G2).
iinv(Lvl, _, G, Gam, Z, impL0, [s(G, Gam1, Z)]) :-
    member(lf(X, imp(P, B)), Gam), ( atom_f(P) ; atomic_in(Lvl, P) ),
    ord_memberchk(lf(X, P), Gam), !,
    rep(Gam, lf(X, imp(P, B)), [lf(X, B)], Gam1).
iinv(_, _, G, Gam, Z, andImpL, [s(G, Gam1, Z)]) :-
    member(lf(X, imp(and(C, D), B)), Gam), !,
    rep(Gam, lf(X, imp(and(C, D), B)), [lf(X, imp(C, imp(D, B)))], Gam1).
iinv(_, _, G, Gam, Z, orImpL, [s(G, Gam1, Z)]) :-
    member(lf(X, imp(or(C, D), B)), Gam), !,
    rep(Gam, lf(X, imp(or(C, D), B)), [lf(X, imp(C, B)), lf(X, imp(D, B))], Gam1).
iinv(Lvl, _, G, Gam, Z, botImpL, [s(G, Gam1, Z)]) :-
    Lvl \== minimal,
    member(lf(X, imp(bot, B)), Gam), !,
    ord_del_element(Gam, lf(X, imp(bot, B)), Gam1).
iinv(_, _, G, Gam, Z, diaL(Y), [s(G1, Gam1, Z)]) :-
    member(lf(X, dia(A)), Gam), !,
    zlabels(G, Gam, Z, Ls), fresh(Ls, Y),
    sort([r(X, Y)|G], G1),
    rep(Gam, lf(X, dia(A)), [lf(Y, A)], Gam1).
iinv(_, _, G, Gam, lf(X, and(A, B)), andR, [s(G, Gam, lf(X, A)), s(G, Gam, lf(X, B))]) :- !.
iinv(_, _, G, Gam, lf(X, imp(A, B)), impR, [s(G, Gam1, lf(X, B))]) :- !,
    add(Gam, [lf(X, A)], Gam1).
iinv(_, _, G, Gam, lf(X, box(A)), boxR(Y), [s(G1, Gam, lf(Y, A))]) :- !,
    labels(G, Gam, [X], Ls), fresh(Ls, Y),
    sort([r(X, Y)|G], G1).

lf_label(lf(X, _), X).

zlabels(G, Gam, Z, Ls) :- lf_label(Z, Lz), labels(G, Gam, [Lz], Ls).

% the other rules: choices, under the budget
ichoice(_, _, G, Gam, lf(X, or(A, _)), _, orR1, [s(G, Gam, lf(X, A))]).
ichoice(_, _, G, Gam, lf(X, or(_, B)), _, orR2, [s(G, Gam, lf(X, B))]).
ichoice(_, F, G, Gam, lf(X, dia(A)), _, diaR(Y), [s(G, Gam, lf(Y, A))]) :-
    labels(G, Gam, [X], Ls), acc(F, Ls, G, X, Y).
ichoice(_, F, G, Gam, Z, H, boxL(X, Y, A), [s(G, Gam1, Z)]) :-
    member(lf(X, box(A)), Gam),
    zlabels(G, Gam, Z, Ls),
    acc(F, Ls, G, X, Y),
    \+ ord_memberchk(lf(Y, A), Gam), \+ memberchk(b(X, Y, A), H),
    add(Gam, [lf(Y, A)], Gam1).
ichoice(_, _, G, Gam, Z, _, impImpL, [s(G, GL, lf(X, imp(C, D))), s(G, GR, Z)]) :-
    member(lf(X, imp(imp(C, D), B)), Gam),
    rep(Gam, lf(X, imp(imp(C, D), B)), [lf(X, imp(D, B))], GL),
    rep(Gam, lf(X, imp(imp(C, D), B)), [lf(X, B)], GR).
ichoice(_, _, G, Gam, Z, _, boxImpL(Y), [s(G1, Gam, lf(Y, C)), s(G, GR, Z)]) :-
    member(lf(X, imp(box(C), B)), Gam),
    zlabels(G, Gam, Z, Ls), fresh(Ls, Y),
    sort([r(X, Y)|G], G1),
    rep(Gam, lf(X, imp(box(C), B)), [lf(X, B)], GR).
ichoice(_, F, G, Gam, Z, _, diaImpL(Y), [s(G, Gam, lf(Y, C)), s(G, GR, Z)]) :-
    member(lf(X, imp(dia(C), B)), Gam),
    zlabels(G, Gam, Z, Ls),
    acc(F, Ls, G, X, Y),
    rep(Gam, lf(X, imp(dia(C), B)), [lf(X, B)], GR).
ichoice(_, F, G, Gam, Z, _, ser(X, Y), [s(G1, Gam, Z)]) :-
    memberchk(ser, F),
    zlabels(G, Gam, Z, Ls),
    member(X, Ls), \+ acc(F, Ls, G, X, _),
    fresh(Ls, Y), sort([r(X, Y)|G], G1).

% =========================================================================
% 4. CLASSICAL LEVEL: G3K* (Negri 2005), multi-succedent
% =========================================================================
% cprove(+F, +G, +Gam, +Del, +W, -Proof): W is the number of worlds that
% may still be created on the branch. All rules are invertible; □L and
% ◇R are saturated over the closure.

cprove(F, G, Gam, Del, W, P) :- cprove(F, G, Gam, Del, W, [], P).

cprove(F, G, Gam, Del, W, H, n(R, cseq(G, Gam, Del), Ps)) :-
    (   member(A, Gam), ord_memberchk(A, Del) -> R = ax, Ps = []
    ;   member(lf(_, bot), Gam) -> R = botL, Ps = []
    ;   cstep(F, G, Gam, Del, W, H, R, Prems, W1)
    ->  (   R = boxL(X, Y, A) -> H1 = [b(X, Y, A)|H]
        ;   R = diaR(X, Y, A) -> H1 = [d(X, Y, A)|H]
        ;   H1 = H ),
        cprems(F, Prems, W1, H1, Ps)
    ).

cprems(_, [], _, _, []).
cprems(F, [c(G, Gam, Del)|Cs], W, H, [P|Ps]) :-
    cprove(F, G, Gam, Del, W, H, P),
    cprems(F, Cs, W, H, Ps).

cstep(_, G, Gam, Del, W, _, andL, [c(G, Gam1, Del)], W) :-
    member(lf(X, and(A, B)), Gam), !, rep(Gam, lf(X, and(A, B)), [lf(X, A), lf(X, B)], Gam1).
cstep(_, G, Gam, Del, W, _, orR, [c(G, Gam, Del1)], W) :-
    member(lf(X, or(A, B)), Del), !, rep(Del, lf(X, or(A, B)), [lf(X, A), lf(X, B)], Del1).
cstep(_, G, Gam, Del, W, _, impR, [c(G, Gam1, Del1)], W) :-
    member(lf(X, imp(A, B)), Del), !,
    add(Gam, [lf(X, A)], Gam1), rep(Del, lf(X, imp(A, B)), [lf(X, B)], Del1).
cstep(F, G, Gam, Del, W, H, boxL(X, Y, A), [c(G, Gam1, Del)], W) :-
    member(lf(X, box(A)), Gam),
    clabels(G, Gam, Del, Ls), acc(F, Ls, G, X, Y),
    \+ memberchk(b(X, Y, A), H), !,
    add(Gam, [lf(Y, A)], Gam1).
cstep(F, G, Gam, Del, W, H, diaR(X, Y, A), [c(G, Gam, Del1)], W) :-
    member(lf(X, dia(A)), Del),
    clabels(G, Gam, Del, Ls), acc(F, Ls, G, X, Y),
    \+ memberchk(d(X, Y, A), H), !,
    add(Del, [lf(Y, A)], Del1).
cstep(_, G, Gam, Del, W, _, orL, [c(G, G1, Del), c(G, G2, Del)], W) :-
    member(lf(X, or(A, B)), Gam), !,
    rep(Gam, lf(X, or(A, B)), [lf(X, A)], G1), rep(Gam, lf(X, or(A, B)), [lf(X, B)], G2).
cstep(_, G, Gam, Del, W, _, andR, [c(G, Gam, D1), c(G, Gam, D2)], W) :-
    member(lf(X, and(A, B)), Del), !,
    rep(Del, lf(X, and(A, B)), [lf(X, A)], D1), rep(Del, lf(X, and(A, B)), [lf(X, B)], D2).
cstep(_, G, Gam, Del, W, _, impL, [c(G, G1, D1), c(G, G2, Del)], W) :-
    member(lf(X, imp(A, B)), Gam), !,
    ord_del_element(Gam, lf(X, imp(A, B)), G0),
    G1 = G0, add(Del, [lf(X, A)], D1), add(G0, [lf(X, B)], G2).
cstep(_, G, Gam, Del, W, _, boxR(Y), [c(G1, Gam, Del1)], W1) :-
    member(lf(X, box(A)), Del), !, W > 0, W1 is W - 1,
    clabels(G, Gam, Del, Ls), fresh(Ls, Y), sort([r(X, Y)|G], G1),
    rep(Del, lf(X, box(A)), [lf(Y, A)], Del1).
cstep(_, G, Gam, Del, W, _, diaL(Y), [c(G1, Gam1, Del)], W1) :-
    member(lf(X, dia(A)), Gam), !, W > 0, W1 is W - 1,
    clabels(G, Gam, Del, Ls), fresh(Ls, Y), sort([r(X, Y)|G], G1),
    rep(Gam, lf(X, dia(A)), [lf(Y, A)], Gam1).
cstep(F, G, Gam, Del, W, _, ser(X, Y), [c(G1, Gam, Del)], W1) :-
    memberchk(ser, F), W > 0,
    clabels(G, Gam, Del, Ls),
    member(X, Ls), \+ acc(F, Ls, G, X, _),
    ( member(lf(X, box(_)), Gam) ; member(lf(X, dia(_)), Del) ), !,
    W1 is W - 1, fresh(Ls, Y), sort([r(X, Y)|G], G1).

clabels(G, Gam, Del, Ls) :- append(Gam, Del, GD), labels(G, GD, [], Ls).

% =========================================================================
% 5. DRIVER
% =========================================================================
% g4m_prove(+Prems, +Goal, +Opts, -Level, -Proof)
% Level: minimal, intuitionistic, classical; fails if no proof is found
% within the bounds (max_budget(N), default 8; max_worlds(N), default 8).

g4m_prove(Prems, Goal, Opts, Level, Proof) :-
    option(system(Sys), Opts, k), frame(Sys, F),
    option(max_budget(MaxB), Opts, 8),
    option(max_worlds(MaxW), Opts, 8),
    partition([X]>>(X = r(_, _)), Prems, G0, Gam0),
    sort(G0, G), sort(Gam0, Gam),
    (   member(Level, [minimal, intuitionistic]),
        between(0, MaxB, B),
        iprove(Level, F, G, Gam, Goal, B, Proof)
    ->  true
    ;   Level = classical,
        between(0, MaxW, W),
        cprove(F, G, Gam, [Goal], W, Proof)
    ->  true
    ).

% g4m/1,2,3: the report in the layout of G4+ (header, level, SZS status,
% "Sequent Calculus Proof" section in bussproofs), so that SWI-Tinker
% renders it with Ctrl-M as it renders the proofs of G4+.
g4m(S) :- g4m(S, k).
g4m(S, Sys) :- g4m(S, Sys, _), !.
g4m(S, Sys, R) :-
    g4m_parse(S, Prems, Goal),
    format('~n--- G4m Proof for: ~w   (system: ~w)~n', [S, Sys]),
    format('-----------------------------------------------------------~n'),
    g4m_section(Prems, Goal, Sys, latex, R).

% g4m_section(+Prems, +Goal, +System, +Mode, -Result): Mode is latex
% (bussproofs) or text (indented, conclusion first). Called by nkm.
g4m_section(Prems, Goal, Sys, Mode, R) :-
    statistics(cputime, T0),
    (   g4m_prove(Prems, Goal, [system(Sys)], Level, P)
    ->  statistics(cputime, T1), T is T1 - T0,
        level_title(Level, LT),
        format('~n--- ~w ---~n~nG4m time: ~3f seconds~n~n', [LT, T]),
        (   g4m_check(P, Sys)
        ->  g4m_size(P, N),
            format('% SZS status Theorem~n~nG4m proof in ~w logic (~w steps, checked)~n~n', [Level, N]),
            format('--- Sequent Calculus Proof ---~n~n'),
            frame(Sys, F), annotate(F, P, PA),
            (   Mode == text -> g4m_text(PA) ; g4m_latex(PA, L), write(L) ), nl,
            R = proof(Level, P)
        ;   format('% SZS status Error~n~nG4m proof REJECTED by the checker~n'), R = rejected(P)
        )
    ;   format('~n% SZS status Unknown~n~nG4m: no proof within the bounds (no countermodel: G4m does not refute)~n'),
        R = none
    ).

% g4m_from_nkt(+Prems, +Concl, -Prems1, -Goal): from nkt's terms (modal
% language: □ is g, ◇ is f, rel(A, B) is A R B) to G4m's
g4m_from_nkt(Ps, C, Ps1, G) :- maplist(from_nkt, Ps, Ps1), from_nkt(C, G).
from_nkt(rel(A, B), r(A, B)) :- !.
from_nkt(lf(X, F), lf(X, F1)) :- nf(F, F1).
nf(g(A), box(B)) :- !, nf(A, B).
nf(f(A), dia(B)) :- !, nf(A, B).
nf(imp(A, B), imp(C, D)) :- !, nf(A, C), nf(B, D).
nf(and(A, B), and(C, D)) :- !, nf(A, C), nf(B, D).
nf(or(A, B), or(C, D)) :- !, nf(A, C), nf(B, D).
nf(F, F).

level_title(minimal, 'Minimal logic').
level_title(intuitionistic, 'Intuitionistic logic').
level_title(classical, 'Classical logic').

g4m_size(n(_, _, Ps), N) :- foldl([P, A0, A]>>( g4m_size(P, K), A is A0 + K ), Ps, 1, N).

% =========================================================================
% 6. INDEPENDENT CHECKER
% =========================================================================
% Each node is checked locally: its rule, applied to its conclusion,
% yields exactly the conclusions of its subproofs. The checker uses its
% own closure computation and does not call the search.

g4m_check(P, Sys) :- frame(Sys, F), chk(F, P).

chk(F, n(R, S, Ps)) :-
    maplist([n(_, Si, _), Si]>>true, Ps, Ss),
    (   ok(R, F, S, Ss) -> true
    ;   format('Checker: wrong ~w at ~w~n', [R, S]), fail
    ),
    maplist(chk(F), Ps).

kl(G, Gam, Z, Ls) :- findall(L, ( member(r(A, B), G), (L = A ; L = B) ), L1),
    findall(L, member(lf(L, _), Gam), L2), lf_label(Z, Lz), sort([Lz|L1], L3), append(L3, L2, L4), sort(L4, Ls).
kacc(F, Ls, G, X, Y) :- closure(F, Ls, G, Cl), memberchk(r(X, Y), Cl).
isset(L) :- sort(L, L).
fresh_in(Y, Ls) :- \+ memberchk(Y, Ls).

ok(ax, _, seq(_, Gam, Z), []) :- memberchk(Z, Gam).
ok(botL, _, seq(_, Gam, _), []) :- memberchk(lf(_, bot), Gam).
ok(andL, _, seq(G, Gam, Z), [seq(G, Gam1, Z)]) :-
    select(lf(X, and(A, B)), Gam, R), sort([lf(X, A), lf(X, B)|R], Gam1).
ok(orL, _, seq(G, Gam, Z), [seq(G, G1, Z), seq(G, G2, Z)]) :-
    select(lf(X, or(A, B)), Gam, R), sort([lf(X, A)|R], G1), sort([lf(X, B)|R], G2).
ok(impL0, _, seq(G, Gam, Z), [seq(G, Gam1, Z)]) :-
    select(lf(X, imp(P, B)), Gam, R), memberchk(lf(X, P), R), sort([lf(X, B)|R], Gam1).
ok(andImpL, _, seq(G, Gam, Z), [seq(G, Gam1, Z)]) :-
    select(lf(X, imp(and(C, D), B)), Gam, R), sort([lf(X, imp(C, imp(D, B)))|R], Gam1).
ok(orImpL, _, seq(G, Gam, Z), [seq(G, Gam1, Z)]) :-
    select(lf(X, imp(or(C, D), B)), Gam, R), sort([lf(X, imp(C, B)), lf(X, imp(D, B))|R], Gam1).
ok(botImpL, _, seq(G, Gam, Z), [seq(G, Gam1, Z)]) :-
    select(lf(_, imp(bot, _)), Gam, Gam1).
ok(impImpL, _, seq(G, Gam, Z), [seq(G, GL, lf(X, imp(C, D))), seq(G, GR, Z)]) :-
    select(lf(X, imp(imp(C, D), B)), Gam, R),
    sort([lf(X, imp(D, B))|R], GL), sort([lf(X, B)|R], GR).
ok(boxImpL(Y), _, seq(G, Gam, Z), [seq(G1, Gam, lf(Y, C)), seq(G, GR, Z)]) :-
    select(lf(X, imp(box(C), B)), Gam, R), kl(G, Gam, Z, Ls), fresh_in(Y, Ls),
    sort([r(X, Y)|G], G1), sort([lf(X, B)|R], GR).
ok(diaImpL(Y), F, seq(G, Gam, Z), [seq(G, Gam, lf(Y, C)), seq(G, GR, Z)]) :-
    select(lf(X, imp(dia(C), B)), Gam, R), kl(G, Gam, Z, Ls), kacc(F, Ls, G, X, Y),
    sort([lf(X, B)|R], GR).
ok(diaL(Y), _, seq(G, Gam, Z), [seq(G1, Gam1, Z)]) :-
    select(lf(X, dia(A)), Gam, R), kl(G, Gam, Z, Ls), fresh_in(Y, Ls),
    sort([r(X, Y)|G], G1), sort([lf(Y, A)|R], Gam1).
ok(andR, _, seq(G, Gam, lf(X, and(A, B))), [seq(G, Gam, lf(X, A)), seq(G, Gam, lf(X, B))]).
ok(orR1, _, seq(G, Gam, lf(X, or(A, _))), [seq(G, Gam, lf(X, A))]).
ok(orR2, _, seq(G, Gam, lf(X, or(_, B))), [seq(G, Gam, lf(X, B))]).
ok(impR, _, seq(G, Gam, lf(X, imp(A, B))), [seq(G, Gam1, lf(X, B))]) :- sort([lf(X, A)|Gam], Gam1).
ok(boxR(Y), _, seq(G, Gam, lf(X, box(A))), [seq(G1, Gam, lf(Y, A))]) :-
    kl(G, Gam, lf(X, box(A)), Ls), fresh_in(Y, Ls), sort([r(X, Y)|G], G1).
ok(diaR(Y), F, seq(G, Gam, lf(X, dia(A))), [seq(G, Gam, lf(Y, A))]) :-
    kl(G, Gam, lf(X, dia(A)), Ls), kacc(F, Ls, G, X, Y).
ok(boxL(X, Y, A), F, seq(G, Gam, Z), [seq(G, Gam1, Z)]) :-
    memberchk(lf(X, box(A)), Gam), kl(G, Gam, Z, Ls), kacc(F, Ls, G, X, Y),
    sort([lf(Y, A)|Gam], Gam1).
ok(ser(X, Y), F, seq(G, Gam, Z), [seq(G1, Gam, Z)]) :-
    memberchk(ser, F), kl(G, Gam, Z, Ls), fresh_in(Y, Ls), sort([r(X, Y)|G], G1).
% classical (G3K*)
ok(ax, _, cseq(_, Gam, Del), []) :- member(A, Gam), memberchk(A, Del), !.
ok(botL, _, cseq(_, Gam, _), []) :- memberchk(lf(_, bot), Gam).
ok(andL, _, cseq(G, Gam, Del), [cseq(G, Gam1, Del)]) :-
    select(lf(X, and(A, B)), Gam, R), sort([lf(X, A), lf(X, B)|R], Gam1).
ok(orR, _, cseq(G, Gam, Del), [cseq(G, Gam, Del1)]) :-
    select(lf(X, or(A, B)), Del, R), sort([lf(X, A), lf(X, B)|R], Del1).
ok(impR, _, cseq(G, Gam, Del), [cseq(G, Gam1, Del1)]) :-
    select(lf(X, imp(A, B)), Del, R), sort([lf(X, A)|Gam], Gam1), sort([lf(X, B)|R], Del1).
ok(orL, _, cseq(G, Gam, Del), [cseq(G, G1, Del), cseq(G, G2, Del)]) :-
    select(lf(X, or(A, B)), Gam, R), sort([lf(X, A)|R], G1), sort([lf(X, B)|R], G2).
ok(andR, _, cseq(G, Gam, Del), [cseq(G, Gam, D1), cseq(G, Gam, D2)]) :-
    select(lf(X, and(A, B)), Del, R), sort([lf(X, A)|R], D1), sort([lf(X, B)|R], D2).
ok(impL, _, cseq(G, Gam, Del), [cseq(G, G1, D1), cseq(G, G2, Del)]) :-
    select(lf(X, imp(A, B)), Gam, R), G1 = R, sort([lf(X, A)|Del], D1), sort([lf(X, B)|R], G2).
ok(boxL(X, Y, A), F, cseq(G, Gam, Del), [cseq(G, Gam1, Del)]) :-
    memberchk(lf(X, box(A)), Gam), append(Gam, Del, GD), kl(G, GD, lf(X, bot), Ls),
    kacc(F, Ls, G, X, Y), sort([lf(Y, A)|Gam], Gam1).
ok(diaR(X, Y, A), F, cseq(G, Gam, Del), [cseq(G, Gam, Del1)]) :-
    memberchk(lf(X, dia(A)), Del), append(Gam, Del, GD), kl(G, GD, lf(X, bot), Ls),
    kacc(F, Ls, G, X, Y), sort([lf(Y, A)|Del], Del1).
ok(boxR(Y), _, cseq(G, Gam, Del), [cseq(G1, Gam, Del1)]) :-
    select(lf(X, box(A)), Del, R), append(Gam, Del, GD), kl(G, GD, lf(X, bot), Ls),
    fresh_in(Y, Ls), sort([r(X, Y)|G], G1), sort([lf(Y, A)|R], Del1).
ok(diaL(Y), _, cseq(G, Gam, Del), [cseq(G1, Gam1, Del)]) :-
    select(lf(X, dia(A)), Gam, R), append(Gam, Del, GD), kl(G, GD, lf(X, bot), Ls),
    fresh_in(Y, Ls), sort([r(X, Y)|G], G1), sort([lf(Y, A)|R], Gam1).
ok(ser(X, Y), F, cseq(G, Gam, Del), [cseq(G1, Gam, Del)]) :-
    memberchk(ser, F), append(Gam, Del, GD), kl(G, GD, lf(X, bot), Ls),
    fresh_in(Y, Ls), sort([r(X, Y)|G], G1).

% =========================================================================
% 7. OUTPUT
% =========================================================================
% Formulas and labels are written as in nkm (w : □p, w R s); rule names
% follow G4+ for the propositional rules (Ax., L0→, L∧→, R→, ...) and
% Negri's labelled calculus for the modal ones (L□, R□, L◇, R◇), with
% L□→ and L◇→ after Iemhoff.

sym(text, and, ' ∧ ').   sym(latex, and, ' \\land ').
sym(text, or, ' ∨ ').    sym(latex, or, ' \\lor ').
sym(text, imp, ' → ').   sym(latex, imp, ' \\to ').
sym(text, neg, '¬').     sym(latex, neg, '\\neg ').
sym(text, bot, '⊥').     sym(latex, bot, '\\bot ').
sym(text, box, '□').     sym(latex, box, '\\Box ').
sym(text, dia, '◇').     sym(latex, dia, '\\Diamond ').
sym(text, rel, ' R ').   sym(latex, rel, ' \\mathrel{R} ').
sym(text, turn, ' ⊢ ').  sym(latex, turn, ' \\vdash ').
sym(text, cturn, ' ⊢ '). sym(latex, cturn, ' \\vdash ').

% precedence: 1 = →, 2 = ∨, 3 = ∧, 4 = unary (as nkt)
fmt(M, F, S) :- fmt(M, F, 0, S).
fmt(M, at(P), _, S) :- !, ( M == latex -> esc(P, S) ; S = P ).
fmt(M, bot, _, S) :- !, sym(M, bot, S).
fmt(M, imp(A, bot), _, S) :- !, fmt(M, A, 4, SA), sym(M, neg, O), atom_concat(O, SA, S).
fmt(M, box(A), _, S) :- !, fmt(M, A, 4, SA), sym(M, box, O), atom_concat(O, SA, S).
fmt(M, dia(A), _, S) :- !, fmt(M, A, 4, SA), sym(M, dia, O), atom_concat(O, SA, S).
fmt(M, and(A, B), C, S) :- !, fmt(M, A, 3, SA), fmt(M, B, 4, SB), sym(M, and, O),
    atomic_list_concat([SA, O, SB], S0), par(C, 3, S0, S).
fmt(M, or(A, B), C, S) :- !, fmt(M, A, 2, SA), fmt(M, B, 3, SB), sym(M, or, O),
    atomic_list_concat([SA, O, SB], S0), par(C, 2, S0, S).
fmt(M, imp(A, B), C, S) :- !, fmt(M, A, 2, SA), fmt(M, B, 1, SB), sym(M, imp, O),
    atomic_list_concat([SA, O, SB], S0), par(C, 1, S0, S).
par(C, P, S0, S) :- ( C > P -> atomic_list_concat(['(', S0, ')'], S) ; S = S0 ).

esc(A, S) :- atomic_list_concat(Ps, '_', A), atomic_list_concat(Ps, '\\_', S).
lab(latex, X, S) :- !, esc(X, S).
lab(_, X, X).

fmt_lf(M, lf(X, A), S) :- lab(M, X, SX), fmt(M, A, SA), format(atom(S), '~w : ~w', [SX, SA]).
fmt_r(M, r(X, Y), S) :- lab(M, X, SX), lab(M, Y, SY), sym(M, rel, R), format(atom(S), '~w~w~w', [SX, R, SY]).

% G ; Gamma |- z : C  (the relational part first, omitted when empty)
fmt_seq(M, seq(G, Gam, Z), S) :- !,
    side(M, G, Gam, L), fmt_lf(M, Z, SZ), sym(M, turn, T),
    format(atom(S), '~w~w~w', [L, T, SZ]).
fmt_seq(M, cseq(G, Gam, Del), S) :-
    side(M, G, Gam, L), maplist(fmt_lf(M), Del, Ds), atomic_list_concat(Ds, ', ', DS),
    sym(M, cturn, T), format(atom(S), '~w~w~w', [L, T, DS]).

side(M, G, Gam, L) :-
    maplist(fmt_r(M), G, Rs), maplist(fmt_lf(M), Gam, Fs),
    atomic_list_concat(Rs, ', ', RS), atomic_list_concat(Fs, ', ', FS),
    (   M == latex -> Sep = ';\\ ' ; Sep = ' ; ' ),
    (   Rs == [] -> L = FS
    ;   Fs == [], M == text -> atomic_list_concat([RS, ' ;'], L)
    ;   Fs == [] -> atomic_list_concat([RS, Sep], L)
    ;   atomic_list_concat([RS, Sep, FS], L)
    ).

% annotate(+Frame, +Proof, -Proof1): for display only (after the check).
% When L□, R◇ or L◇→ uses a relation x R y that is not in the sequent but
% in its closure, the rule is shown with the frame conditions that give
% it (the smallest set): L□ (trans), R◇ (refl), ...
annotate(F, n(R, S, Ps), n(R1, S, Ps1)) :-
    maplist(annotate(F), Ps, Ps1),
    (   used_rel(R, S, X, Y), seq_graph(S, G, Ls), \+ memberchk(r(X, Y), G),
        why(F, Ls, G, X, Y, Why)
    ->  R1 = via(R, Why)
    ;   R1 = R
    ).

used_rel(boxL(X, Y, _), _, X, Y).
used_rel(diaR(X, Y, _), _, X, Y).
used_rel(diaR(Y), seq(_, _, lf(X, _)), X, Y).
used_rel(diaImpL(Y), seq(_, Gam, _), X, Y) :- member(lf(X, imp(dia(_), _)), Gam), !.

seq_graph(seq(G, Gam, Z), G, Ls) :- kl(G, Gam, Z, Ls).
seq_graph(cseq(G, Gam, Del), G, Ls) :- append(Gam, Del, GD), kl(G, GD, lf(w, bot), Ls).

why(F, Ls, G, X, Y, Why) :-
    include([C]>>memberchk(C, [refl, sym, trans, eucl]), F, Hs),
    length(Hs, N), between(1, N, K), length(Why, K),
    subseq_of(Hs, Why), closure(Why, Ls, G, Cl), memberchk(r(X, Y), Cl), !.

subseq_of([], []).
subseq_of([X|Xs], [X|Ys]) :- subseq_of(Xs, Ys).
subseq_of([_|Xs], Ys) :- subseq_of(Xs, Ys).

% rule names: text and LaTeX
rule_name(M, via(R, Why), N) :- !,
    rule_name(M, R, N0), atomic_list_concat(Why, ', ', W),
    (   M == latex -> format(atom(N), '~w_{\\mathrm{~w}}', [N0, W])
    ;   format(atom(N), '~w (~w)', [N0, W])
    ).
rule_name(M, R, N) :- functor(R, F, _), rn(F, T, L), ( M == latex -> N = L ; N = T ).
rn(ax,      'Ax.',  'Ax.').
rn(botL,    'L⊥',   'L\\bot').
rn(andL,    'L∧',   'L\\land').
rn(orL,     'L∨',   'L\\lor').
rn(impL0,   'L0→',  'L0\\to').
rn(andImpL, 'L∧→',  'L\\land\\to').
rn(orImpL,  'L∨→',  'L\\lor\\to').
rn(botImpL, 'L⊥→',  'L\\bot\\to').
rn(impImpL, 'L→→',  'L\\to\\to').
rn(impL,    'L→',   'L\\to').
rn(andR,    'R∧',   'R\\land').
rn(orR1,    'R∨',   'R\\lor').
rn(orR2,    'R∨',   'R\\lor').
rn(orR,     'R∨',   'R\\lor').
rn(impR,    'R→',   'R\\to').
rn(boxL,    'L□',   'L\\Box').
rn(boxR,    'R□',   'R\\Box').
rn(diaL,    'L◇',   'L\\Diamond').
rn(diaR,    'R◇',   'R\\Diamond').
rn(boxImpL, 'L□→',  'L\\Box\\to').
rn(diaImpL, 'L◇→',  'L\\Diamond\\to').
rn(ser,     'ser',  '\\mathrm{ser}').

% text: the proof as an indented list, conclusion first
g4m_text(P) :- g4m_text(P, 1).
g4m_text(n(R, S, Ps), D) :-
    fmt_seq(text, S, SS), rule_name(text, R, RN), I is D * 2, tab(I),
    format('~w   (~w)~n', [SS, RN]),
    D1 is D + 1, forall(member(P, Ps), g4m_text(P, D1)).

% LaTeX: bussproofs, as the sequent proofs of G4+
g4m_latex(P, S) :-
    with_output_to(string(S), ( writeln('\\begin{prooftree}'), lx(P), writeln('\\end{prooftree}') )).
lx(n(R, S, Ps)) :-
    forall(member(P, Ps), lx(P)),
    rule_name(latex, R, RN), fmt_seq(latex, S, LS), length(Ps, K),
    (   K =:= 0 -> format('\\AxiomC{}~n\\RightLabel{\\scriptsize{$~w$}}~n\\UnaryInfC{$~w$}~n', [RN, LS])
    ;   K =:= 1 -> format('\\RightLabel{\\scriptsize{$~w$}}~n\\UnaryInfC{$~w$}~n', [RN, LS])
    ;   format('\\RightLabel{\\scriptsize{$~w$}}~n\\BinaryInfC{$~w$}~n', [RN, LS])
    ).
