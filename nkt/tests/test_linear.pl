:- encoding(utf8).
% Proof search in N(Kl): conn< and trans< on schema instances.
% Each case must be proved, checked, and refuted in no transitive frame
% bound (the countermodel tree of Kl must not find a countermodel).

:- use_module(library(plunit)).
:- ensure_loaded(helpers).

linear_case(Name, Ps, C) :-
    source_file(linear_case(_, _, _), Src),
    file_directory_name(Src, Dir),
    format(atom(F), '~w/linear_cases.pl', [Dir]),
    read_file_to_terms(F, Cs, [encoding(utf8)]),
    member(c(Name, Ps, C), Cs).

:- begin_tests(linear_schemas).

test(proved, [forall(linear_case(N, Ps, C))]) :-
    nkt_countermodel(Ps, C, kl, 6, R), R \= countermodel(_),
    call_with_time_limit(10, nkt_prove(Ps, C, [trans, conn], P)),
    nkt_check(P, Ps, [trans, conn]),
    ignore(N = N).

:- end_tests(linear_schemas).
