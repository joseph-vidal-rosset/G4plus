:- encoding(utf8).
% Extensions of N(Kl) (Volpe, section 4.2.3): unbounded time (ser_R,
% ser_L) and dense time (dens<). Each axiom is derivable with its rule,
% and refuted without it; countermodels with clusters (finite linear
% quasi-orders, unfolded by bulldozing).

:- use_module(library(plunit)).
:- ensure_loaded(helpers).

:- prolog_load_context(directory, D),
   atom_concat(D, '/../web/composer.html', F),
   assertz(composer_file(F)).

:- begin_tests(extensions).

% SER_R, SER_L (Volpe derives SER_R as b : F(A ∨ ¬A))
test(ser_r_axiom) :- proves("⊢ b : F(A ∨ ¬A)", [system(kl), ser_r]).
test(ser_l_axiom) :- proves("⊢ b : P(A ∨ ¬A)", [system(kl), ser_l]).
test(ser_r_needed) :- refuted("⊢ b : F(A ∨ ¬A)", kl).
test(ser_l_not_ser_r) :- refuted("⊢ b : F(A ∨ ¬A)", [conn, ser_l]).
test(ser_valid_closes) :- closes("⊢ b : F(A ∨ ¬A)", [conn, ser_r]).
% the D axioms
test(d_future) :- proves("⊢ b : GQ → FQ", [system(kl), ser_r]).
test(d_past) :- proves("⊢ b : HQ → PQ", [system(kl), ser_l]).
% seriality without linearity (a step towards modal logic)
test(d_serial_frames) :- proves("⊢ b : GQ → FQ", [ser_r]).
test(d_not_kt) :- refuted("⊢ b : GQ → FQ", kt).

% DENS_R, DENS_L and their converses
test(dens_r_axiom) :- proves("⊢ b : FQ → FFQ", [system(kl), dens]).
test(dens_l_axiom) :- proves("⊢ b : PQ → PPQ", [system(kl), dens]).
test(dens_gg) :- proves("⊢ b : GGQ → GQ", [system(kl), dens]).
test(dens_hh) :- proves("⊢ b : HHQ → HQ", [system(kl), dens]).
test(dens_needed) :- refuted("⊢ b : FQ → FFQ", kl).
% unbounded but not dense: a cluster at each end (Z after bulldozing)
test(dens_not_from_ser, [true(Ws == [s, t, u, x])]) :-
    nkt_parse("⊢ x : FQ → FFQ", Ps, C),
    nkt_countermodel(Ps, C, [conn, ser_r, ser_l], 7, countermodel(model(Ws, _, _, _))).
test(ser_not_from_dens) :- refuted("⊢ b : F(A ∨ ¬A)", [conn, dens]).

% clusters are needed in Kl itself: F⊤ ∧ GF⊤ holds at the start of ω
test(kl_cluster_countermodel, [true(R == [x-x])]) :-
    nkt_parse("⊢ x : ¬(F¬⊥ ∧ GF¬⊥)", Ps, C),
    nkt_countermodel(Ps, C, kl, 7, countermodel(model(_, R, _, _))).
% cyclic relational premisses cannot be bulldozed: no countermodel
test(kl_cyclic_premisses, [fail]) :-
    refuted("b < c, c < b ⊢ b : Q", kl).

% the display tree agrees with the countermodel search
test(trees_agree, [forall(ext_case(S, F))]) :-
    nkt_parse(S, Ps, C),
    nkt_countermodel(Ps, C, F, 7, R),
    nkt_tree(Ps, C, F, 7, T),
    (   R = countermodel(_) -> nkt:tr_has_open(T) ; \+ nkt:tr_has_open(T) ).

ext_case("⊢ b : F(A ∨ ¬A)", kl).
ext_case("⊢ b : F(A ∨ ¬A)", [conn, ser_r]).
ext_case("⊢ b : FQ → FFQ", [conn, dens]).
ext_case("⊢ b : FQ → FFQ", [conn, ser_r, ser_l]).
ext_case("⊢ x : ¬(F¬⊥ ∧ GF¬⊥)", kl).
ext_case("⊢ b : GQ → FQ", [ser_r]).

% the checker
test(geo_without_option, [fail]) :-
    nkt_parse("⊢ b : FQ → FFQ", Ps, C),
    nkt_prove(Ps, C, [system(kl), dens], P),
    with_output_to(string(_), nkt_check(P, Ps, [system(kl)])).
test(geo_not_fresh, [fail]) :-
    Bad = rule(geo(ser_r, [b, c]), lf(b, f(at('Q'))),
               [rule(fI, lf(b, f(at('Q'))), [prem(lf(c, at('Q'))), asm(rel(b, c), 1)], [])],
               [1]),
    with_output_to(string(_), nkt_check(Bad, [lf(c, at('Q'))], [ser_r])).
test(geo_correct) :-
    Ok = rule(geo(ser_r, [b, c]), lf(b, f(imp(bot, bot))),
              [rule(fI, lf(b, f(imp(bot, bot))),
                    [rule(impI, lf(c, imp(bot, bot)), [asm(lf(c, bot), 2)], [2]),
                     asm(rel(b, c), 1)], [])],
              [1]),
    nkt_check(Ok, [], [ser_r]).

% names of systems as options
test(names, [forall(name_case(A, B))]) :-
    nkt:normalize_opts(A, _, CA), nkt:normalize_opts(B, _, CB), CA == CB.
name_case(kl, [system(kl)]).
name_case([kl, dens], [system(kl), dens]).
name_case(linq, [system(kl), ser_r, ser_l, dens]).
name_case(k4t, [trans]).
name_case([system(k4t)], [trans]).
name_case(kt, []).
test(name_proves) :- proves("⊢ b : FQ → FFQ", linq).
test(unknown_option, [fail]) :-
    with_output_to(string(_), nkt:normalize_opts([lnq], _, _)).

% the query builder (web/composer.html) offers only options the prover knows
test(composer_options) :-
    composer_file(F),
    read_file_to_string(F, S, [encoding(utf8)]),
    atomic_list_concat(Parts, 'value="', S),
    Parts = [_|Rest],
    findall(V, ( member(P, Rest), once(sub_atom(P, Bf, _, _, '"')), sub_atom(P, 0, Bf, _, V),
                 V \== '', \+ sub_atom(V, _, _, _, ' ') ), Vs0),
    sort(Vs0, Vs),
    Vs \== [],
    % auto: the weakest system, prove/1 of the SWI-Tinker demo (no option)
    forall(( member(V, Vs), V \== auto ), nkt:normalize_opts([V], _, _)).

% prove/1 of the SWI-Tinker demo: the weakest tense system
test(weakest_k4t, [nondet]) :-
    with_output_to(string(Out), nkt_weakest("⊢ b : FFQ → FQ")),
    sub_string(Out, _, _, _, "Weakest system(s) in which it is valid: K4t.").

:- end_tests(extensions).
