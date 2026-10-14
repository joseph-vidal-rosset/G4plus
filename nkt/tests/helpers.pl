:- encoding(utf8).
% Helpers shared by the test files.

:- use_module('../nkt').

% proves(+Sequent, +Opts): a proof is found and accepted by the checker
proves(S, Opts) :-
    norm(Opts, O),
    nkt_parse(S, Ps, C),
    nkt_prove(Ps, C, O, P),
    nkt_check(P, Ps, O).

% refuted(+Sequent, +Frame): a verified countermodel exists in the frame
refuted(S, Frame) :-
    nkt_parse(S, Ps, C),
    nkt_countermodel(Ps, C, Frame, 7, countermodel(_)).

% closes(+Sequent, +Frame): the countermodel tree closes (validity)
closes(S, Frame) :-
    nkt_parse(S, Ps, C),
    nkt_countermodel(Ps, C, Frame, 7, closed).

% options as accepted by nkt/2 -> options for nkt_prove/4
norm(O0, O) :-
    (   memberchk(system(kl), O0) -> union(O0, [trans, conn], O) ; O = O0 ).

% LaTeX output of a case: lemmas first, then the main proof
case_latex(S, Opts, Tex) :-
    norm(Opts, O),
    nkt_parse(S, Ps, C),
    nkt_prove(Ps, C, O, P),
    findall(L, ( sub_lemma(P, LP), nkt_latex_string(LP, L) ), Ls),
    nkt_latex_string(P, M),
    append(Ls, [M], All),
    atomic_list_concat(All, '\n', Tex).

sub_lemma(lemma(_, _, P), P).
sub_lemma(rule(_, _, Ps, _), P) :- member(Q, Ps), sub_lemma(Q, P).
