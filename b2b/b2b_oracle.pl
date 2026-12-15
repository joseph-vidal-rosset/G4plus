% b2b_oracle.pl -- cross-check of BethToBell against G4+ (bounded_level/3)
% on random closed formulas.  Usage: swipl b2b_oracle.pl, then agree(400, 3).
% Run from the b2b/ directory of the G4plus repository.
:- ['../g4mic_nanocop.pl'].
:- use_module(bethtobell).
g4_level(F, Level, R) :-
    copy_term(F, FC), prepare(FC, [], F0), subst_neg(F0, F1), subst_bicond(F1, F2),
    reset_limit_flag,
    (   bounded_level(F2, Level, _) -> R = yes
    ;   nb_current(g4_limit_hit, true) -> R = limit
    ;   R = no ).

% random closed formulas in G4+ syntax, atom variables
rf(0, Vs, F) :- !, random_between(0, 4, K),
    (   K < 2 -> random_member(F, [p, r])
    ;   ( Vs == [] -> T = a ; random_member(T, [a|Vs]), random_member(T2, Vs) ),
        ( K == 4, Vs \== [] -> F = s(T, T2) ; random_member(P, [p, q]), F =.. [P, T] ) ).
rf(D, Vs, F) :- D1 is D-1, random_between(0, 11, K), length(Vs, NV),
    (   K < 2 -> rf(0, Vs, F)
    ;   K < 3 -> rf(D1, Vs, A), F = '~'(A)
    ;   K < 4 -> rf(D1, Vs, A), rf(D1, Vs, B), F = (A & B)
    ;   K < 6 -> rf(D1, Vs, A), rf(D1, Vs, B), F = (A | B)
    ;   K < 8 -> rf(D1, Vs, A), rf(D1, Vs, B), F = (A => B)
    ;   K < 9 -> rf(D1, Vs, A), rf(D1, Vs, B), F = (A <=> B)
    ;   NV < 2 -> nth1(I, [x,y], V), I =:= NV+1, rf(D1, [V|Vs], A),
                  ( K < 10 -> F = '!'(':'([V],A)) ; F = '?'(':'([V],A)) )
    ;   rf(D1, Vs, F) ).

agree(N, D) :-
    set_random(seed(11)), forall(member(K,[ok,bad,unk,glim]), flag(K,_,0)),
    forall(between(1, N, _),
      ( rf(D, [], F),
        b2b_parse(F, I),
        b2b_beth(I, [], _, BS), b2b_bell(I, [], _, KS),
        g4_level(F, classical, GC), g4_level(F, intuitionistic, GI),
        check_one(F, I, BS, GC, classical),
        check_one(F, I, KS, GI, intuitionistic) )),
    forall(member(K,[ok,bad,unk,glim]), (flag(K,V,V), format("~w: ~w  ", [K,V]))), nl.

check_one(F, I, S, G, L) :-
    (   G == limit -> flag(glim, X, X+1)
    ;   S == unknown -> flag(unk, X, X+1)
    ;   S == closed, G == yes -> flag(ok, X, X+1)
    ;   S = open(M), G == no,
        ( L == classical -> \+ b2b_classical_true(M, I) ; \+ b2b_forces(M, I) ) -> flag(ok, X, X+1)
    ;   flag(bad, X, X+1), format("DISAGREE (~w): ~w  b2b=~w g4=~w~n", [L, F, S, G]) ).
