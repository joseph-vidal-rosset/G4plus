:- encoding(utf8).
% The derivations given in Volpe's thesis (Verona, 2010), chapter 4:
% the axioms KG and GP (proof of theorem 4.5), TRANS_R and CONN_R (proof
% of theorem 4.7), SER_R and DENS_R (section 4.2.3), and their mirror
% images, which Volpe omits. For each, the prover must find a derivation
% with the same rules, in the same order, as Volpe's (the rules listed
% from the root, left to right). Two notational differences:
%   - Volpe's CONN_R applies ∧E to a ternary conjunction; here ∧ is
%     binary, so each of his ∧E steps is one or two steps;
%   - Volpe's SER_R derives c : A ∨ ¬A by ⊥E from c : A ∧ ¬A; here, by
%     ⊥E from c : ¬(A ∨ ¬A), with ∨I1 and ∨I2 (∨ is primitive since 0.16.0,
%     with Volpe's derived rules ∨I1, ∨I2, ∨E of his figure 4.2).
% Each axiom is also refuted in the system without the rule it needs.

:- use_module(library(plunit)).
:- ensure_loaded(helpers).

:- begin_tests(volpe).

% rules of a proof, from the root, left to right
rules(rule(N0, _, Ps, _), [N|L]) :- !,
    rule_label(N0, N),
    foldl([P, A0, A]>>( rules(P, S), append(A0, S, A) ), Ps, [], L).
rules(_, []).

rule_label(geo(Name, _), Name) :- !.
rule_label(N0, N) :- functor(N0, N, _).

derivation(S, Opts, Rules) :-
    norm(Opts, O),
    nkt_parse(S, Ps, C),
    nkt_prove(Ps, C, O, P),
    nkt_check(P, Ps, O),
    rules(P, Rules).

% theorem 4.5: KG and GP (KH and HF are "very similar")
test(kg, [true(R == [impI, impI, gI, impE, gE, gE])]) :-
    derivation("⊢ b : G(A → B) → (GA → GB)", kt, R).
test(kh, [true(R == [impI, impI, hI, impE, hE, hE])]) :-
    derivation("⊢ b : H(A → B) → (HA → HB)", kt, R).
test(gp, [true(R == [impI, gI, pI])]) :-
    derivation("⊢ b : A → GPA", kt, R).
test(hf, [true(R == [impI, hI, fI])]) :-
    derivation("⊢ b : A → HFA", kt, R).

% theorem 4.7: TRANS_R and CONN_R (TRANS_L, CONN_L "completely symmetrical")
test(trans_r, [true(R == [impI, gI, gI, trans, gE])]) :-
    derivation("⊢ b : GA → GGA", k4t, R).
test(trans_l, [true(R == [impI, hI, hI, trans, hE])]) :-
    derivation("⊢ b : HA → HHA", k4t, R).
% Volpe: ⊃I, GI, HI, conn< with premiss b : A (∧E) and branches [d : A],
% [b < d] (GE on b : GA, by ∧E), [d < b] (HE on b : HA, by ∧E)
test(conn_r, [true(R == [impI, gI, hI, conn, andE2, andE1,
                         gE, andE2, hE, andE1, andE1])]) :-
    derivation("⊢ b : HA ∧ A ∧ GA → GHA", kl, R).
test(conn_l, [true(R == [impI, hI, gI, conn, andE2, andE1,
                         gE, andE2, hE, andE1, andE1])]) :-
    derivation("⊢ b : HA ∧ A ∧ GA → HGA", kl, R).

% section 4.2.3: SER_R (ser_R, FI, then ⊥E for A ∨ ¬A) and DENS_R (⊃I, FE, dens<, FI, FI)
test(ser_r, [true(R == [ser_r, fI, botE, impE, orI1, botE, impE, orI2])]) :-
    derivation("⊢ b : F(A ∨ ¬A)", [kl, ser_r], R).
test(ser_l, [true(R == [ser_l, pI, botE, impE, orI1, botE, impE, orI2])]) :-
    derivation("⊢ b : P(A ∨ ¬A)", [kl, ser_l], R).
test(dens_r, [true(R == [impI, fE, dens, fI, fI])]) :-
    derivation("⊢ b : FA → FFA", [kl, dens], R).
test(dens_l, [true(R == [impI, pE, dens, pI, pI])]) :-
    derivation("⊢ b : PA → PPA", [kl, dens], R).

% each axiom needs its rule
test(trans_needed) :- refuted("⊢ b : GA → GGA", kt).
test(conn_needed) :- refuted("⊢ b : HA ∧ A ∧ GA → GHA", [trans]).
test(ser_needed) :- refuted("⊢ b : F(A ∨ ¬A)", kl).
test(dens_needed) :- refuted("⊢ b : FA → FFA", [conn, ser_r, ser_l]).

% Volpe's remark (section 4.2.2): from b < c and c < b alone, N(Kl)
% derives no contradiction, though no linear order has such points
test(relational_premisses, [fail]) :-
    proves("b < c, c < b ⊢ b : ⊥", [system(kl), max_depth(6)]).
test(relational_premisses_valid) :-
    closes("b < c, c < b ⊢ b : ⊥", kl).

:- end_tests(volpe).
