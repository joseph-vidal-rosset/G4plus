:- encoding(utf8).
:- ['../nkt/nkt.pl'].
:- use_module(g4m).

case("□(p → q) → (□p → □q)", k).   case("□(p → q) → (◇p → ◇q)", k).
case("□(p ∧ q) → □p ∧ □q", k).     case("□p ∧ □q → □(p ∧ q)", k).
case("◇(p ∨ q) → ◇p ∨ ◇q", k).     case("◇p ∨ ◇q → ◇(p ∨ q)", k).
case("□p ∧ ◇q → ◇(p ∧ q)", k).     case("□p → ¬◇¬p", k).
case("¬◇¬p → □p", k).              case("◇p → ¬□¬p", k).
case("¬□¬p → ◇p", k).              case("◇⊥ → ⊥", k).
case("□p → p", t).                 case("p → ◇p", t).
case("□p → ◇p", d).                case("◇(p → p)", d).
case("p → □◇p", b).                case("◇□p → p", b).
case("□p → □□p", k4).              case("◇◇p → ◇p", k4).
case("□p → □□p", s4).              case("□◇□◇p → □◇p", s4).
case("◇p → □◇p", k5).              case("◇□p → □p", k5).
case("◇p → □◇p", s5).              case("◇□p → □p", s5).
case("□p → ◇p", kd45).             case("□p → □□p", kd45).
case("□(□p → p)", s4).             case("□(p ∨ ¬p)", k).
case("w : □p, w R v ⊢ v : p", k).  case("□p ⊢ ◇p", d).
% non-theorems
case("□p → p", k).                 case("□p → ◇p", k).
case("p → □◇p", t).                case("□p → □□p", t).
case("◇p → □◇p", s4).              case("◇□p → □p", s4).
case("□(p ∨ q) → □p ∨ □q", k).     case("□◇p → ◇□p", s4).
case("□p → p", kd45).

nd_size(prem(_), 0).
nd_size(asm(_, _), 0).
nd_size(lemma(_, _, P), N) :- nd_size(P, N).
nd_size(rule(_, _, Ps, _), N) :- foldl([P, A0, A]>>( nd_size(P, K), A is A0 + K ), Ps, 1, N).

nkm_run(S, Sys, V, N, T) :-
    statistics(cputime, T0),
    nkt:with_lang(modal, (
        nkt:normalize_opts(Sys, O, F), nkt_parse(S, Ps, C),
        nkt_countermodel(Ps, C, F, 7, CM),
        (   CM = countermodel(_) -> V = countermodel, N = '-'
        ;   nkt_prove(Ps, C, O, P) -> V = proof, nd_size(P, N)
        ;   V = none, N = '-' ) )),
    statistics(cputime, T1), T is (T1 - T0) * 1000.

g4m_run(S, Sys, V, N, T) :-
    statistics(cputime, T0),
    g4m_parse(S, Ps, G),
    (   g4m_prove(Ps, G, [system(Sys)], L, P)
    ->  ( g4m_check(P, Sys) -> V = L ; V = rejected ), g4m_size(P, N)
    ;   V = none, N = '-' ),
    statistics(cputime, T1), T is (T1 - T0) * 1000.

run :-
    format("~w~t~32|~w~t~39|~w~t~52|~w~t~58|~w~t~67|~w~t~82|~w~t~88|~w~n",
           [formula, sys, 'nkm', 'ND', 'ms', 'g4m', 'seq', 'ms']),
    forall(case(S, Sys),
      ( nkm_run(S, Sys, V1, N1, T1), g4m_run(S, Sys, V2, N2, T2),
        format("~w~t~32|~w~t~39|~w~t~52|~w~t~58|~1f~t~67|~w~t~82|~w~t~88|~1f~n",
               [S, Sys, V1, N1, T1, V2, N2, T2]) )).
