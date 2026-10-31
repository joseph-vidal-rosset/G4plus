:- encoding(utf8).
% The proof checker must reject faulty derivations.

:- use_module(library(plunit)).
:- ensure_loaded(helpers).

:- begin_tests(checker).

% ∧I_TL is rejected when the tl option is absent
test(tl_without_option, [fail]) :-
    nkt_parse("b : ¬(PQ ∧ FQ), d < b, b < c ⊢ b : ¬Q", Ps, C),
    nkt_prove(Ps, C, [tl], P),
    with_output_to(string(_), nkt_check(P, Ps, [])).

% PE: the eigenlabel c occurs in an open premiss
test(pe_not_fresh, [fail]) :-
    Bad = rule(pE(c), lf(b, bot),
               [ prem(lf(b, p(at('Q')))),
                 rule(botE, lf(b, bot),
                      [rule(impE, lf(c, bot),
                            [prem(lf(c, imp(at('Q'), bot))), asm(lf(c, at('Q')), 1)], [])],
                      []) ],
               [1]),
    with_output_to(string(_),
        nkt_check(Bad, [lf(b, p(at('Q'))), lf(c, imp(at('Q'), bot))], [])).

% GI: the eigenlabel occurs in an open premiss
test(gi_not_fresh, [fail]) :-
    Bad = rule(gI(c), lf(b, g(at('Q'))), [prem(lf(c, at('Q')))], [1]),
    with_output_to(string(_), nkt_check(Bad, [lf(c, at('Q'))], [])).

% →E with premisses at different labels
test(impe_labels, [fail]) :-
    Bad = rule(impE, lf(b, at('R')),
               [prem(lf(b, imp(at('Q'), at('R')))), prem(lf(c, at('Q')))], []),
    with_output_to(string(_),
        nkt_check(Bad, [lf(b, imp(at('Q'), at('R'))), lf(c, at('Q'))], [])).

% trans< without the option
test(trans_without_option, [fail]) :-
    nkt_parse("⊢ x : GQ → GGQ", Ps, C),
    nkt_prove(Ps, C, [trans], P),
    with_output_to(string(_), nkt_check(P, Ps, [])).

% an open assumption that is not a premiss
test(open_assumption, [fail]) :-
    nkt_check(asm(lf(b, at('Q')), 1), [], []).

% a correct proof is accepted
test(correct_accepted) :-
    nkt_parse("⊢ x : Q → GPQ", Ps, C),
    nkt_prove(Ps, C, [], P),
    nkt_check(P, Ps, []).

:- end_tests(checker).
