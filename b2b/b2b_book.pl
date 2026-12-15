% b2b_book.pl -- the examples and exercises of Logical Options (2001),
% sections 2.2 and 5.3, checked against G4+ (bounded_level/3).
% Run from the b2b/ directory: swipl b2b_book.pl, then book.
:- ['../g4mic_nanocop.pl'].
:- use_module(bethtobell).

g4_level(F, Level, R) :-
    copy_term(F, FC), prepare(FC, [], F0), subst_neg(F0, F1), subst_bicond(F1, F2),
    reset_limit_flag,
    (   bounded_level(F2, Level, _) -> R = yes
    ;   nb_current(g4_limit_hit, true) -> R = limit
    ;   R = no ).

b('p.56 Juliet',  ((![x]:(l(x,r) => l(j,x))) & l(r,r)) => l(j,j)).
b('p.57 unicorns satisfiable', ~ ((![x]:(u(x) => f(x))) & (![x]:(u(x) => ~ f(x))))).
b('p.59 EI: premisses satisfiable', ((?[x]:c(x)) & ~ c(d)) => #).
b('p.60 Cretans', (((![x]:(c(x) => ![y]:(a(y) => l(x,y)))) & (![x]:(h(x) => a(x)))) & c(e)) => ?[x]: ![y]:(h(y) => l(x,y))).
b('p.90 loop', (![x]: ?[y]: r(x,y)) => ?[y]: ![x]: r(x,y)).
b('p.90 loop bis', (![x]: ?[y]: r(x,y)) => ?[z]: r(z,z)).
% the same with y twice: G4+ 1.4 proved it (bound variable captured by
% unification); a regression test for safe_memberchk/3
b('p.90 loop ter', (![x]: ?[y]: r(x,y)) => ?[y]: r(y,y)).
b('2.2.1 2a', (![x]:(p & q(x))) <=> (p & ![x]:q(x))).
b('2.2.1 2b', (![x]:(p | q(x))) <=> (p | ![x]:q(x))).
b('2.2.1 2c', (?[x]:(p & q(x))) <=> (p & ?[x]:q(x))).
b('2.2.1 2d', (?[x]:(p | q(x))) <=> (p | ?[x]:q(x))).
b('2.2.1 2e', (![x]:(p => q(x))) <=> (p => ![x]:q(x))).
b('2.2.1 2f', (![x]:(q(x) => p)) <=> ((?[x]:q(x)) => p)).
b('2.2.1 2g', (?[x]:(p => q(x))) <=> (p => ?[x]:q(x))).
b('2.2.1 2h', (?[x]:(q(x) => p)) <=> ((![x]:q(x)) => p)).
b('2.2.1 3a', ?[x]:(p(x) => ![y]:p(y))).
b('2.2.1 3b', ?[x]:((?[y]:p(y)) => p(x))).
b('2.2.1 3c', ![x]: ![y]: ![z]:((r(x,y) & r(y,z)) => r(x,z))).
b('2.2.1 3d', ((?[x]:p(x)) & (?[x]:q(x))) => ?[x]:(p(x) & q(x))).
b('2.2.1 3e', (![x]:(p(x) | q(x))) => ((![x]:p(x)) | (![x]:q(x)))).
b('p.218', (~ ?[x]:p(x)) => ![x]: ~ p(x)).
b('p.218 bis', (![x]: ~ p(x)) => ~ ?[x]:p(x)).
b('p.219', (~ ![x]:p(x)) => ?[x]: ~ p(x)).
b('p.219 bis', ![x]:(p(x) | ~ p(x))).
b('p.220', ~ ~ ![x]:(p(x) | ~ p(x))).
b('5.3.1 1a', ?[y]:((?[x]:f(x)) => f(y))).
b('5.3.1 1b', ?[x]:(f(x) => ![y]:f(y))).
b('5.3.1 1c', ((![x]:f(x)) | (?[x]: ~ f(x))) => ?[x]:(f(x) => ![y]:f(y))).
b('5.3.1 1d', (?[x]: ~ f(x)) => ~ ![x]:f(x)).
b('5.3.1 1e', (![x]:f(x)) => ~ ?[x]: ~ f(x)).
b('5.3.1 1f', (~ ?[x]: ~ f(x)) => ![x]:f(x)).
b('5.3.1 1g', (~ ![x]: ~ f(x)) => ?[x]:f(x)).
b('5.3.1 1h', (?[x]:f(x)) | (![x]: ~ f(x))).
b('5.3.1 2', (![x]: ~ ~ a(x)) => ~ ~ ![x]:a(x)).

v(closed, valid). v(open(_), invalid). v(unknown, unknown).
agree(valid, yes). agree(invalid, no). agree(unknown, _).

book :-
    forall(b(Name, F),
      ( b2b_parse(F, I),
        b2b_beth(I, [], _, BS), v(BS, BV),
        b2b_bell(I, [], _, KS), v(KS, KV),
        g4_level(F, classical, GC), g4_level(F, intuitionistic, GI),
        ( BS = open(M) -> ( b2b_classical_true(M, I) -> BC = ' MODEL WRONG' ; BC = '' ) ; BC = '' ),
        ( KS = open(K) -> ( b2b_forces(K, I) -> KC = ' MODEL WRONG' ; KC = '' ) ; KC = '' ),
        ( (agree(BV, GC) ; GC == limit), (agree(KV, GI) ; GI == limit) -> Ok = ok ; Ok = 'DISAGREE' ),
        format("~w~t~32|classical: ~w~w (G4+ ~w)~t~66|intuitionistic: ~w~w (G4+ ~w)  ~w~n",
               [Name, BV, BC, GC, KV, KC, GI, Ok]) )).

% all the examples in one commented LaTeX file
book_tex(File) :-
    findall(F, b(_, F), Fs),
    b2b_all(Fs, File, [latex(commented)]).
