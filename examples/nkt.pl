:- encoding(utf8).
% =========================================================================
% nkt.pl -- A temporal logic prover: countermodel search and proof search
%           for Volpe's labeled natural deduction systems N(Kt), N(Kl)
%           and their extensions (terminology as in Volpe's thesis: the
%           genus is temporal logic; Kt is the minimal Priorean tense
%           logic, Kl the linear tense logic)
% =========================================================================
%
% Reference system: M. Volpe, Labeled Natural Deduction for Temporal
% Logics, PhD thesis, Verona, 2010, figs. 4.1-4.3 and section 4.2.3
% (unbounded and dense time).
%
% Language (primitive):
%   phi ::= p | ⊥ | phi ∧ phi | phi -> phi | P phi | F phi | H phi | G phi
% Definitions:            ¬phi    := phi -> ⊥
%                         phi∨psi := ¬phi -> psi        (input only)
% Labeled formulas  b : phi      Relational formulas  b < c
%
% Rules: ->I, ->E, ⊥E (classical, label may change), GI, GE, HI, HE
%        (Volpe fig. 4.1), ∧I, ∧E1, ∧E2, PI, FI, PE, FE (fig. 4.2,
%        conclusion label x of PE/FE arbitrary), and optionally trans<
%        and conn< (fig. 4.3, N(Kl)), ser_R, ser_L, dens< (4.2.3), plus,
%        on explicit request only, the unsound rule ∧I_TL (∧I across
%        labels: b : A and c : B give b : A ∧ B).
%        Frame conditions (countermodels) and relational rules (proofs)
%        are tables (sections 4a and 5a).
% Modal logic (nkm/2): □ and ◇ are read as G and F, the relation is
%        written R, and the modal systems are frame conditions (refl, sym,
%        eucl, ser, trans): labeled natural deduction for modal logics in
%        the style of Simpson (1994) and Viganò (2000), on the same core.
%
% Pipeline (nkt/2):
%   1. countermodel search by labeled trees (unsigned trees after Jeffrey
%      1967 and Copeland, "Tense Trees", NDJFL 1983), every
%      countermodel being checked by an independent model checker;
%   2. if no countermodel: proof search (iterative deepening,
%      intercalation style, eager PE/FE, classical ⊥E as last resort);
%   3. every proof found is checked by an independent proof checker;
%   4. output: text tree and bussproofs LaTeX (MathJax-compatible).
%
% Input syntax (string):
%   "x : ¬P(Q ∧ FQ) ⊢ x : ¬(PQ ∧ FQ)"
%   "b : ¬(PQ ∧ FQ), d < b, b < c |- b : ~Q"
%   ASCII: ~ & | => # |- (-> also accepted)     Unicode: ¬ ∧ ∨ → ⊥ ⊢ ≺
%   P, F, H, G are the tense operators: PQ, FQ, P(Q ∧ FQ), GPQ, H¬Q ...
%   (an atom therefore cannot begin with an uppercase P, F, H or G)
%
% Options for nkt/2:
%   system(kt)   minimal tense logic (default)
%   trans        add trans<  (countermodels: transitive frames)
%   system(kl)   N(Kl) = N(Kt) + trans< + conn< (strict linear frames)
%   tl           add the rule ∧I_TL (unsound; countermodel
%                search is still run and reported)
%   lemma(S)     prove the labeled formula S first, then use it
%   max_depth(N) proof-search depth bound (default 30)
%   max_worlds(N) countermodel size bound (default 7)
%   ser_r, ser_l (ser = both), dens   Volpe's ser_R, ser_L, dens< (4.2.3):
%                no last point, no first point, dense time
%   inferences(N) bound on the proof search (default 30 000 000)
%   geo_max(N)   at most N applications of ser_R, ser_L, dens< on a branch
%                of the proof search (default 4)
%   latex(false) do not print bussproofs code
%   output(text) Unicode trees and Fitch proofs (default output(latex):
%                ASCII text and raw LaTeX, as G4+, drawn by SWI-Tinker)
%   tree(false)  do not print the countermodel tree
%   fitch(false) do not print the Fitch-style proof (fitch.sty, J. W. Klüwer)
%   trans_place(use)  keep trans< where it is used (default: as low as
%                possible)
%
% Author: Joseph Vidal-Rosset, with Claude (prototype, October 2026)
% =========================================================================

:- module(nkt, [ nkt_version/1,
                 nkt_weakest/1, nkm_weakest/1, nkt_tinker_prove/1,
                 nkt/1, nkt/2, nkt/3,
                 nkm/1, nkm/2, nkm/3, nkm_help/0, nkm_page/0,
                 nkt_parse/3, nkt_parse_lf/2,
                 nkt_countermodel/5,
                 nkt_prove/4, nkt_limit_reached/0, nkt_help/0, nkt_page/0,
                 nkt_check/3,
                 nkt_tree/5, nkt_tree_text/1, nkt_tree_ascii/1, nkt_tree_latex/2,
                 nkt_fitch_lines/3, nkt_fitch_text/2, nkt_fitch_latex/2,
                 nkt_fitch_latex_string/3, nkt_fitch_html_string/3,
                 nkt_text/1, nkt_latex/1, nkt_latex_string/2,
                 nkt_fmt/3,
                 nkt_html/2, nkt_html/3
               ]).

% G4m (../g4m/g4m.pl), when it is there and not loaded yet (in SWI-Tinker,
% prover_loader.pl loads it at start): the sequent proofs of nkm
:- (   current_module(g4m) -> true
   ;   prolog_load_context(directory, D),
       atom_concat(D, '/../g4m/g4m.pl', F),
       (   exists_file(F) -> use_module(F, []) ; true ) ).


% Standard operators, local to this module: a host program (G4+ and
% nanoCoP declare op(400, xfx, =), op(500, xfy, :), op(500, fy, !), ...)
% must not change how this file is read.
:- op(700, xfx, =).
:- op(200, xfy, :).
:- op(1100, xfy, '|').
:- op(0, fy, !).
:- op(0, xf, !).
:- op(0, fy, ?).
:- op(0, fy, ~).
:- op(0, fx, $).
:- op(0, xfy, &).
:- op(0, xfy, =>).
:- op(0, xfy, <=>).
:- op(0, fy, all).
:- op(0, fy, ex).

:- use_module(library(lists)).
:- use_module(library(apply)).
:- use_module(library(ordsets)).
:- use_module(library(option)).
% Lambdas (library(yall)) are compiled at load time, as they are anyway
% when yall is already loaded: a lambda then sees only its parameters and
% the variables declared in {...}/, so every lambda that uses a variable of
% its clause declares it.  Without this, the first load ran the lambdas
% interpreted and a reload (once yall was loaded) compiled them without
% their variables: the next proof looped.
:- use_module(library(yall)).

nkt_version('0.17.4').

% =========================================================================
% 1. FORMULAS
% =========================================================================
% Internal representation: at(Name), bot, imp(A,B), and(A,B), or(A,B),
% p(A), f(A), g(A), h(A)
% Labeled formula: lf(Label, Formula);  relational formula: rel(L1, L2)

neg_f(A, imp(A, bot)).
and_f(A, B, and(A, B)).
or_f(A, B, or(A, B)).

is_and(and(A, B), A, B).

% The language: temporal (default) or modal (nkm/2). In the modal
% language □ is read as G and ◇ as F, the relation is written R, and the
% frame conditions are those of the modal systems (refl, sym, trans, eucl,
% ser): the search, the checker and the renderers are the same.
lang(L) :- ( nb_current(nkt_lang, modal) -> L = modal ; L = temporal ).
modal :- nb_current(nkt_lang, modal).

with_lang(L, G) :-
    (   nb_current(nkt_lang, L0) -> true ; L0 = temporal ),
    setup_call_cleanup(nb_setval(nkt_lang, L), G, nb_setval(nkt_lang, L0)).

% =========================================================================
% 2. PARSER
% =========================================================================

nkt_parse(Text, Premisses, Conclusion) :-
    text_chars(Text, Cs),
    tokens(Cs, Toks0),
    % modal language: a formula alone is a theorem to prove
    (   modal, \+ memberchk(turn, Toks0) -> Toks = [turn|Toks0] ; Toks = Toks0 ),
    (   phrase(sequent(Ps0, C0), Toks)
    ->  iff_expand(Ps0, Premisses), iff_expand(C0, Conclusion)
    ;   throw(error(syntax_error(nkt_sequent), Text))
    ).

% nkt_parse_dirs(+Text, -Premisses, -Conclusions): as nkt_parse/3, but a
% principal biconditional gives its two directions, as in G4+
nkt_parse_dirs(Text, Premisses, Cs) :-
    text_chars(Text, Chs), tokens(Chs, Toks0),
    (   modal, \+ memberchk(turn, Toks0) -> Toks = [turn|Toks0] ; Toks = Toks0 ),
    (   phrase(sequent(Ps0, C0), Toks)
    ->  iff_expand(Ps0, Premisses),
        (   C0 = lf(L, iff(A, B))
        ->  iff_expand(lf(L, imp(A, B)), C1), iff_expand(lf(L, imp(B, A)), C2), Cs = [C1, C2]
        ;   iff_expand(C0, C), Cs = [C]
        )
    ;   throw(error(syntax_error(nkt_sequent), Text))
    ).

iff_expand(iff(A, B), and(imp(A1, B1), imp(B1, A1))) :- !, iff_expand(A, A1), iff_expand(B, B1).
iff_expand(T, T) :- atomic(T), !.
iff_expand(at(X), at(X)) :- !.
iff_expand(T0, T) :- T0 =.. [F|As0], maplist(iff_expand, As0, As), T =.. [F|As].

nkt_parse_lf(Text, Item) :-
    text_chars(Text, Cs),
    tokens(Cs, Toks),
    (   phrase(item(Item0), Toks)
    ->  iff_expand(Item0, Item)
    ;   throw(error(syntax_error(nkt_formula), Text))
    ).

text_chars(T, Cs) :-
    (   is_list(T) -> atom_chars(A, T), atom_chars(A, Cs)
    ;   atom_chars(T, Cs)
    ).

tokens([], []).
tokens([C|Cs], Ts) :- char_type(C, space), !, tokens(Cs, Ts).
tokens(['|','-'|Cs], [turn|Ts]) :- !, tokens(Cs, Ts).
tokens(['⊢'|Cs], [turn|Ts]) :- !, tokens(Cs, Ts).
tokens(['-','>'|Cs], [imp|Ts]) :- !, tokens(Cs, Ts).
tokens(['<','=','>'|Cs], [iff|Ts]) :- !, tokens(Cs, Ts).
tokens(['↔'|Cs], [iff|Ts]) :- !, tokens(Cs, Ts).
tokens(['=','>'|Cs], [imp|Ts]) :- !, tokens(Cs, Ts).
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
tokens(['('|Cs], [lp|Ts]) :- !, tokens(Cs, Ts).
tokens([')'|Cs], [rp|Ts]) :- !, tokens(Cs, Ts).
tokens([','|Cs], [comma|Ts]) :- !, tokens(Cs, Ts).
tokens([':'|Cs], [colon|Ts]) :- !, tokens(Cs, Ts).
tokens(['<','>'|Cs], [dia|Ts]) :- !, tokens(Cs, Ts).
tokens(['[',']'|Cs], [box|Ts]) :- !, tokens(Cs, Ts).
tokens(['□'|Cs], [box|Ts]) :- !, tokens(Cs, Ts).
tokens(['◇'|Cs], [dia|Ts]) :- !, tokens(Cs, Ts).
tokens(['◊'|Cs], [dia|Ts]) :- !, tokens(Cs, Ts).
tokens(['<'|Cs], [lt|Ts]) :- !, tokens(Cs, Ts).
tokens(['≺'|Cs], [lt|Ts]) :- !, tokens(Cs, Ts).
tokens([C|Cs], [id(A)|Ts]) :-
    id_char(C), !,
    id_rest(Cs, Rest, Cs1),
    atom_chars(A, [C|Rest]),
    tokens(Cs1, Ts).
tokens([C|_], _) :-
    throw(error(syntax_error(unexpected_char(C)), _)).

id_char(C) :- char_type(C, alnum), !.
id_char('_').
id_char('\'').

id_rest([C|Cs], [C|R], Cs1) :- id_char(C), !, id_rest(Cs, R, Cs1).
id_rest(Cs, [], Cs).

sequent(Ps, C) --> premisses(Ps), [turn], item(C), { C = lf(_, _) }.
sequent([], C) --> [turn], item(C), { C = lf(_, _) }.

premisses([P|Ps]) --> item(P), ( [comma] -> premisses(Ps) ; { Ps = [] } ).

item(rel(A, B)) --> [id(A), lt, id(B)], !.
item(rel(A, B)) --> { modal }, [id(A), id('R'), id(B)], !.
item(lf(L, F)) --> [id(L), colon], !, form(F).
% modal language: an unlabeled formula is at the world w
item(lf(w, F)) --> { modal }, form(F).

% A ↔ B, the weakest connective; as in G4+, it is (A → B) ∧ (B → A)
% inside a formula (iff_expand/2), and a principal biconditional is
% proved in its two directions (nkt/3)
form(F) --> impf(A), ( [iff] -> form(B), { F = iff(A, B) } ; { F = A } ).
impf(F) --> disj(A), ( [imp] -> impf(B), { F = imp(A, B) } ; { F = A } ).

disj(F) --> conj(A), disj_rest(A, F).
disj_rest(A, F) --> [or], !, conj(B), { or_f(A, B, AB) }, disj_rest(AB, F).
disj_rest(A, A) --> [].

conj(F) --> unary(A), conj_rest(A, F).
conj_rest(A, F) --> [and], !, unary(B), { and_f(A, B, AB) }, conj_rest(AB, F).
conj_rest(A, A) --> [].

unary(F) --> [neg], !, unary(A), { neg_f(A, F) }.
unary(bot) --> [bot], !.
unary(g(F)) --> [box], !, unary(F).
unary(f(F)) --> [dia], !, unary(F).
unary(F) --> [lp], !, form(F), [rp].
unary(F) --> [id(A)], { atom_chars(A, Cs) },
    (   { modal } -> { F = at(A) } ; id_unary(Cs, F) ).

id_unary(['P'], p(X)) --> !, unary(X).
id_unary(['F'], f(X)) --> !, unary(X).
id_unary(['G'], g(X)) --> !, unary(X).
id_unary(['H'], h(X)) --> !, unary(X).
id_unary(['P'|R], p(X)) --> !, id_unary(R, X).
id_unary(['G'|R], g(X)) --> !, id_unary(R, X).
id_unary(['H'|R], h(X)) --> !, id_unary(R, X).
id_unary(['F'|R], f(X)) --> !, id_unary(R, X).
id_unary(Cs, at(A)) --> { atom_chars(A, Cs) }.

% =========================================================================
% 3. PRINTING FORMULAS (text and LaTeX)
% =========================================================================
% Precedence: 1 = →, 2 = ∨, 3 = ∧, 4 = unary/atomic.

nkt_fmt(Mode, X, S) :- fmt_item(Mode, X, S).

fmt_item(M, lf(L, F), S) :- !,
    fmt_label(M, L, LS), fmt_f(M, F, 0, FS),
    format(atom(S), '~w : ~w', [LS, FS]).
fmt_item(M, rel(A, B), S) :- !,
    fmt_label(M, A, AS), fmt_label(M, B, BS), rel_sym(M, R),
    format(atom(S), '~w ~w ~w', [AS, R, BS]).
fmt_item(M, F, S) :- fmt_f(M, F, 0, S).

fmt_label(latex, L, S) :- !, latex_escape(L, S).
fmt_label(_, L, L).

latex_escape(A, S) :-
    atom_chars(A, Cs),
    foldl([C, Acc0, Acc]>>( C == '_' -> atom_concat(Acc0, '\\_', Acc)
                          ; atom_concat(Acc0, C, Acc) ), Cs, '', S).

sym(text, neg, '¬').
sym(text, and, ' ∧ ').
sym(text, or, ' ∨ ').
sym(text, imp, ' → ').
sym(text, bot, '⊥').
sym(ascii, neg, '~').
sym(ascii, and, ' & ').
sym(ascii, or, ' | ').
sym(ascii, imp, ' => ').
sym(ascii, bot, '#').
sym(latex, neg, '\\neg ').
sym(latex, and, ' \\land ').
sym(latex, or, ' \\lor ').
sym(latex, imp, ' \\to ').
sym(latex, bot, '\\bot ').

fmt_f(M, F, Ctx, S) :-
    is_and(F, A, B), !,
    fmt_f(M, A, 3, SA), fmt_f(M, B, 4, SB), sym(M, and, Op),
    atomic_list_concat([SA, Op, SB], S0), paren(Ctx, 3, S0, S).
fmt_f(M, or(A, B), Ctx, S) :- !,
    fmt_f(M, A, 2, SA), fmt_f(M, B, 3, SB), sym(M, or, Op),
    atomic_list_concat([SA, Op, SB], S0), paren(Ctx, 2, S0, S).
fmt_f(M, imp(A, bot), _, S) :- !,
    fmt_f(M, A, 4, SA), sym(M, neg, Op), atom_concat(Op, SA, S).
fmt_f(M, imp(A, B), Ctx, S) :- !,
    fmt_f(M, A, 2, SA), fmt_f(M, B, 1, SB), sym(M, imp, Op),
    atomic_list_concat([SA, Op, SB], S0), paren(Ctx, 1, S0, S).
fmt_f(M, p(A), _, S) :- !, fmt_f(M, A, 4, SA), tense_op(M, 'P', O), atom_concat(O, SA, S).
fmt_f(M, f(A), _, S) :- !, fmt_f(M, A, 4, SA), tense_op(M, 'F', O), atom_concat(O, SA, S).
fmt_f(M, g(A), _, S) :- !, fmt_f(M, A, 4, SA), tense_op(M, 'G', O), atom_concat(O, SA, S).
fmt_f(M, h(A), _, S) :- !, fmt_f(M, A, 4, SA), tense_op(M, 'H', O), atom_concat(O, SA, S).
fmt_f(M, bot, _, S) :- !, sym(M, bot, S).
fmt_f(latex, at(A), _, S) :- !, latex_escape(A, S).
fmt_f(_, at(A), _, A).

% tense operators: bold in LaTeX (\mathbf{P}Q), plain in text; in the
% modal language G and F are written □ and ◇
tense_op(M, X, O) :- modal, modal_op(M, X, O), !.
tense_op(latex, X, O) :- !, format(atom(O), '\\mathbf{~w}', [X]).
tense_op(_, X, X).

modal_op(latex, 'G', '\\Box ').
modal_op(latex, 'F', '\\Diamond ').
modal_op(ascii, 'G', '[]').
modal_op(ascii, 'F', '<>').
modal_op(_, 'G', '□').
modal_op(_, 'F', '◇').

% the relation: b < c (temporal), w R v (modal)
rel_sym(latex, '\\mathrel{R}') :- modal, !.
rel_sym(_, 'R') :- modal, !.
rel_sym(_, '<').

paren(Ctx, Prec, S0, S) :-
    (   Ctx > Prec -> atomic_list_concat(['(', S0, ')'], S) ; S = S0 ).

% =========================================================================
% 4. COUNTERMODEL SEARCH: labeled trees (Copeland-style)
% =========================================================================
% Signed labeled formulas: tt(L,F) ("F is true at L"), ff(L,F) ("false").
% The displayed trees are unsigned (Jeffrey, Copeland): tt(L,F) is written
% L : F and ff(L,F) is written L : ¬F (section 8b).
% A branch: st(Signed, Rel, Labels, Eqs); Eqs records label identifications
% made by the connectedness split (b = c).
%
% Frames are given by a list of conditions on <, as data (section 4a):
%   trans  transitive              conn   connected (with trans: linear)
%   ser_r  no last point           ser_l  no first point
%   dens   dense
% kt = [], trans = [trans], kl = [trans, conn]. The universal-existential
% conditions (ser_r, ser_l, dens) are tree rules that add a point or an
% edge, exactly as the witness rules of P, F, H, G do.
%
% Search modes. In connected frames the search is first run on strict
% (irreflexive) finite linear orders. If it finds no countermodel within
% the bound, or if the frame has no last or first point or is dense (no
% finite strict linear order is then a model), it is run on finite linear
% quasi-orders: reflexive points are allowed and stand for clusters. By
% bulldozing (Segerberg 1970, Burgess 1984) such a model unfolds into a
% strict linear order with the same conditions that makes the same labeled
% formulas true (a reflexive cluster is replaced by copies of Z, or of Q
% for dense time), provided the relational premisses are acyclic, which
% is checked.
%
% The search is iterated on a bound K on the number of points. A new point
% is created for an unwitnessed tt(L, P A) / tt(L, F A) when the bound
% allows it; otherwise an existing point is reused. Every open branch is
% turned into a model and the model is checked against the sequent.
%
% Result: countermodel(Model) | closed (the tree closes: valid in the
% frame class) | unknown.

nkt_countermodel(Prems, Concl, Spec, MaxW, Result) :-
    frame_conds(Spec, Cs),
    findall(L, (member(X, [Concl|Prems]), item_label(X, L)), Ls0),
    sort(Ls0, Labels),
    length(Labels, N0),
    findall(tt(L, F), member(lf(L, F), Prems), T0),
    Concl = lf(CL, CF),
    findall(A-B, member(rel(A, B), Prems), R0),
    sort([ff(CL, CF)|T0], Sig0),
    sort(R0, Rel0),
    Max is max(MaxW, N0),
    frame_modes(Cs, Modes),
    cm_modes(Modes, Cs, N0, Max, st(Sig0, Rel0, Labels, []), Prems, Concl, Result).

cm_modes([Mode|Ms], Cs, N0, Max, St, Prems, Concl, Result) :-
    cm_iterate(N0, Max, St, fm(Cs, Mode), Prems, Concl, R0),
    (   R0 == unknown, Ms \== []
    ->  cm_modes(Ms, Cs, N0, Max, St, Prems, Concl, Result)
    ;   Result = R0
    ).

item_label(lf(L, _), L).
item_label(rel(A, _), A).
item_label(rel(_, B), B).

cm_iterate(K, Max, St, Frame, Prems, Concl, Result) :-
    nb_setval(nkt_cut, false),
    (   cm_saturate(Frame, K, St, Open),
        cm_model(Frame, Open, Model),
        verify_countermodel(Frame, Model, Prems, Concl)
    ->  Result = countermodel(Model)
    ;   nb_getval(nkt_cut, false)
    ->  Result = closed
    ;   K < Max
    ->  K1 is K + 1,
        cm_iterate(K1, Max, St, Frame, Prems, Concl, Result)
    ;   Result = unknown
    ).

% the relation closed under the universal frame conditions: transitivity,
% and for the modal systems reflexivity, symmetry, euclideanness
rel_closure(F, Ls, R, RC) :-
    (   fhas(F, refl) -> findall(X-X, member(X, Ls), Rf0), sort(Rf0, Rf), ord_union(R, Rf, R1)
    ;   R1 = R ),
    rel_close(F, R1, RC).

rel_close(F, R, RC) :-
    findall(E, rel_step(F, R, E), New0), sort(New0, New),
    ord_union(R, New, R1),
    (   R1 == R -> RC = R ; rel_close(F, R1, RC) ).

rel_step(F, R, A-C) :- fhas(F, trans), member(A-B, R), member(B-C, R).
rel_step(F, R, B-A) :- fhas(F, sym), member(A-B, R).
rel_step(F, R, B-C) :- fhas(F, eucl), member(A-B, R), member(A-C, R).

trans_closure(R, RC) :-
    findall(A-C, (member(A-B, R), member(B-C, R)), New0),
    sort(New0, New),
    ord_union(R, New, R1),
    (   R1 == R -> RC = R ; trans_closure(R1, RC) ).

cm_closed(Frame, Sig, RC) :-
    (   memberchk(tt(_, bot), Sig)
    ;   member(tt(L, F), Sig), memberchk(ff(L, F), Sig)
    ;   strict_linear(Frame), member(A-A, RC)
    ), !.

% deterministic (non-branching) expansion
cm_det(Sig, RC, New) :-
    findall(S, cm_det1(Sig, RC, S), New0),
    sort(New0, New1),
    ord_subtract(New1, Sig, New).

cm_det1(Sig, _, tt(L, A)) :- member(ff(L, imp(A, _)), Sig).
cm_det1(Sig, _, ff(L, B)) :- member(ff(L, imp(_, B)), Sig).
cm_det1(Sig, RC, ff(Y, A)) :- member(ff(L, p(A)), Sig), member(Y-L, RC).
cm_det1(Sig, RC, ff(Y, A)) :- member(ff(L, f(A)), Sig), member(L-Y, RC).
cm_det1(Sig, RC, tt(Y, A)) :- member(tt(L, g(A)), Sig), member(L-Y, RC).
cm_det1(Sig, RC, tt(Y, A)) :- member(tt(L, h(A)), Sig), member(Y-L, RC).
cm_det1(Sig, _, tt(L, A)) :- member(tt(L, and(A, _)), Sig).
cm_det1(Sig, _, tt(L, B)) :- member(tt(L, and(_, B)), Sig).
cm_det1(Sig, _, ff(L, A)) :- member(ff(L, or(A, _)), Sig).
cm_det1(Sig, _, ff(L, B)) :- member(ff(L, or(_, B)), Sig).

cm_saturate(Frame, K, st(Sig0, Rel0, Ls, Eqs), Open) :-
    rel_closure(Frame, Ls, Rel0, RC),
    \+ cm_closed(Frame, Sig0, RC),
    cm_det(Sig0, RC, New),
    (   New \== []
    ->  ord_union(Sig0, New, Sig1),
        cm_saturate(Frame, K, st(Sig1, RC, Ls, Eqs), Open)
    ;   cm_branch(Frame, K, st(Sig0, RC, Ls, Eqs), Open)
    ).

% 1. connectedness: every two points are comparable or equal
cm_branch(F, K, st(Sig, RC, Ls, Eqs), Open) :-
    fhas(F, conn),
    member(X, Ls), member(Y, Ls), X @< Y,
    \+ memberchk(X-Y, RC), \+ memberchk(Y-X, RC), !,
    (   ord_add_element(RC, X-Y, R1), cm_saturate(F, K, st(Sig, R1, Ls, Eqs), Open)
    ;   ord_add_element(RC, Y-X, R1), cm_saturate(F, K, st(Sig, R1, Ls, Eqs), Open)
    ;   cm_merge(Y, X, st(Sig, RC, Ls, Eqs), St1), cm_saturate(F, K, St1, Open)
    ).
% 2. true implication: branching
cm_branch(Frame, K, st(Sig, RC, Ls, Eqs), Open) :-
    member(tt(L, imp(A, B)), Sig),
    \+ memberchk(ff(L, A), Sig), \+ memberchk(tt(L, B), Sig), !,
    (   ord_add_element(Sig, ff(L, A), S1), cm_saturate(Frame, K, st(S1, RC, Ls, Eqs), Open)
    ;   ord_add_element(Sig, tt(L, B), S1), cm_saturate(Frame, K, st(S1, RC, Ls, Eqs), Open)
    ).
% 2b. false conjunction: branching
cm_branch(Frame, K, st(Sig, RC, Ls, Eqs), Open) :-
    member(ff(L, and(A, B)), Sig),
    \+ memberchk(ff(L, A), Sig), \+ memberchk(ff(L, B), Sig), !,
    (   ord_add_element(Sig, ff(L, A), S1), cm_saturate(Frame, K, st(S1, RC, Ls, Eqs), Open)
    ;   ord_add_element(Sig, ff(L, B), S1), cm_saturate(Frame, K, st(S1, RC, Ls, Eqs), Open)
    ).
% 2c. true disjunction: branching
cm_branch(Frame, K, st(Sig, RC, Ls, Eqs), Open) :-
    member(tt(L, or(A, B)), Sig),
    \+ memberchk(tt(L, A), Sig), \+ memberchk(tt(L, B), Sig), !,
    (   ord_add_element(Sig, tt(L, A), S1), cm_saturate(Frame, K, st(S1, RC, Ls, Eqs), Open)
    ;   ord_add_element(Sig, tt(L, B), S1), cm_saturate(Frame, K, st(S1, RC, Ls, Eqs), Open)
    ).
% 3. existential formula (true P/F, false H/G) without witness
cm_branch(Frame, K, st(Sig, RC, Ls, Eqs), Open) :-
    member(S, Sig), wit(S, Dir, L, Y, SY),
    \+ ( member(Y, Ls), related(Dir, Y, L, RC), memberchk(SY, Sig) ), !,
    cm_witness(Frame, K, Dir, L, Y, SY, st(Sig, RC, Ls, Eqs), St1),
    cm_saturate(Frame, K, St1, Open).
% 4. frame condition (no last point, no first point, density) not met
cm_branch(Frame, K, st(Sig, RC, Ls, Eqs), Open) :-
    frame_need(Frame, RC, Ls, Need), !,
    need_option(Need, K, Ls, Eqs, nkt_cut, opt(New, Edges, _, _, _)),
    ord_union(Ls, New, Ls1),
    sort(Edges, E1), ord_union(RC, E1, R1),
    cm_saturate(Frame, K, st(Sig, R1, Ls1, Eqs), Open).
% 5. saturated and open
cm_branch(_, _, St, St).

wit(tt(L, p(A)), past, L, Y, tt(Y, A)).
wit(tt(L, f(A)), fut, L, Y, tt(Y, A)).
wit(ff(L, h(A)), past, L, Y, ff(Y, A)).
wit(ff(L, g(A)), fut, L, Y, ff(Y, A)).

related(past, Y, L, RC) :- memberchk(Y-L, RC).
related(fut, Y, L, RC) :- memberchk(L-Y, RC).

edge(past, Y, L, Y-L).
edge(fut, Y, L, L-Y).

cm_witness(_, K, Dir, L, Y, SY, st(Sig, RC, Ls, Eqs), St) :-
    length(Ls, N),
    (   N < K
    ->  findall(Z, member(Z=_, Eqs), Zs), append(Ls, Zs, Used),
        fresh_label(Used, C), Y = C,
        edge(Dir, C, L, E),
        ord_add_element(RC, E, R1),
        ord_add_element(Sig, SY, S1),
        ord_add_element(Ls, C, Ls1),
        St = st(S1, R1, Ls1, Eqs)
    ;   nb_setval(nkt_cut, true), fail
    ).
cm_witness(_, _, Dir, L, Y, SY, st(Sig, RC, Ls, Eqs), st(S1, RC, Ls, Eqs)) :-
    member(Y, Ls), related(Dir, Y, L, RC),
    ord_add_element(Sig, SY, S1).
cm_witness(Frame, _, Dir, L, Y, SY, st(Sig, RC, Ls, Eqs), st(S1, R1, Ls, Eqs)) :-
    \+ strict_linear(Frame),
    member(Y, Ls), \+ related(Dir, Y, L, RC),
    edge(Dir, Y, L, E),
    ord_add_element(RC, E, R1),
    ord_add_element(Sig, SY, S1).

cm_merge(Y, X, st(Sig, RC, Ls, Eqs), st(Sig1, RC1, Ls1, [Y=X|Eqs1])) :-
    maplist(subst_signed(Y, X), Sig, Sig0), sort(Sig0, Sig1),
    maplist(subst_edge(Y, X), RC, RC0), sort(RC0, RC1),
    ord_del_element(Ls, Y, Ls1),
    maplist(subst_eq(Y, X), Eqs, Eqs1).

subst_signed(Y, X, tt(L, F), tt(L1, F)) :- subst_l(Y, X, L, L1).
subst_signed(Y, X, ff(L, F), ff(L1, F)) :- subst_l(Y, X, L, L1).
subst_edge(Y, X, A-B, A1-B1) :- subst_l(Y, X, A, A1), subst_l(Y, X, B, B1).
subst_eq(Y, X, Z=W, Z=W1) :- subst_l(Y, X, W, W1).
subst_l(Y, X, L, L1) :- ( L == Y -> L1 = X ; L1 = L ).

fresh_label(Used, L) :-
    member(L, [s, t, u, v, w, y, z, s1, t1, u1, v1, w1, s2, t2, u2, v2, w2,
               s3, t3, u3, v3, w3, s4, t4, u4, v4, w4]),
    \+ memberchk(L, Used), !.

% ---- 4a. frames as data --------------------------------------------------
% fm(Conditions, Mode): Conditions is a sorted list of frame conditions,
% Mode = strict | cluster (see above).

frame_conds(kt, []) :- !.
frame_conds(trans, [trans]) :- !.
frame_conds(kl, [conn, trans]) :- !.
frame_conds(Cs0, Cs) :- is_list(Cs0), !,
    (   memberchk(conn, Cs0) -> union(Cs0, [trans], Cs1) ; Cs1 = Cs0 ),
    msort(Cs1, Cs2), list_to_set(Cs2, Cs).

frame_modes(Cs, Modes) :-
    (   memberchk(conn, Cs)
    ->  (   ( memberchk(ser_r, Cs) ; memberchk(ser_l, Cs) ; memberchk(dens, Cs) )
        ->  Modes = [cluster]
        ;   Modes = [strict, cluster]
        )
    ;   Modes = [strict]
    ).

fhas(fm(Cs, _), C) :- memberchk(C, Cs).

strict_linear(fm(Cs, strict)) :- memberchk(conn, Cs).

% frame_need(+Frame, +Rel, +Points, -Need): an unmet condition of the form
% "for all ... there is ..."
frame_need(F, RC, Ls, ser_r(X)) :-
    fhas(F, ser_r), member(X, Ls), \+ memberchk(X-_, RC), !.
frame_need(F, RC, Ls, ser_l(X)) :-
    fhas(F, ser_l), member(X, Ls), \+ memberchk(_-X, RC), !.
frame_need(F, RC, _, dens(X, Y)) :-
    fhas(F, dens), member(X-Y, RC),
    \+ ( member(X-Z, RC), memberchk(Z-Y, RC) ), !.

% need_option(+Need, +K, +Points, +Eqs, +CutFlag, -opt(NewPoints, Edges,
% Rule, Refs, Note)): a new point (within the bound K), or an existing one
need_option(Need, K, Ls, Eqs, Flag, opt([C], Edges, RN, Refs, Note)) :-
    length(Ls, N),
    (   N < K -> true ; nb_setval(Flag, true), fail ),
    findall(Z, member(Z=_, Eqs), Zs), append(Ls, Zs, Used),
    fresh_label(Used, C),
    need_edges(Need, C, Edges, RN, Refs),
    format(atom(Note), 'new point ~w', [C]).
need_option(Need, _, Ls, _, _, opt([], Edges, RN, Refs, Note)) :-
    member(Y, Ls),
    need_edges(Need, Y, Edges, RN, Refs),
    format(atom(Note), 'existing point ~w', [Y]).

need_edges(ser_r(X), Y, [X-Y], 'ser_R', []).
need_edges(ser_l(X), Y, [Y-X], 'ser_L', []).
need_edges(dens(X, Z), Y, [X-Y, Y-Z], 'dens<', [r(X, Z)]).

% ---- models ----------------------------------------------------------------
% model(Worlds, Rel, Val, Lambda): Val = [Atom-Worlds], Lambda = [Label-World]

cm_model(Frame, st(Sig, Rel, Ls, Eqs), model(Ls, RC, Val, Lambda)) :-
    rel_closure(Frame, Ls, Rel, RC),
    findall(Q, member(tt(_, at(Q)), Sig), Qs0),
    findall(Q, member(ff(_, at(Q)), Sig), Qs1),
    append(Qs0, Qs1, Qs2), sort(Qs2, Qs),
    findall(Q-Ws, ( member(Q, Qs),
                    findall(W, member(tt(W, at(Q)), Sig), Ws0), sort(Ws0, Ws) ),
            Val),
    findall(L-L, member(L, Ls), Lam0),
    findall(Y-X, member(Y=X, Eqs), Lam1),
    append(Lam0, Lam1, Lam2), sort(Lam2, Lambda).

lambda(model(_, _, _, Lam), L, W) :- ( memberchk(L-W, Lam) -> true ; W = L ).

holds(M, rel(A, B)) :- !,
    lambda(M, A, WA), lambda(M, B, WB),
    M = model(_, R, _, _), memberchk(WA-WB, R).
holds(M, lf(L, F)) :- lambda(M, L, W), eval(M, W, F).

eval(model(_, _, V, _), W, at(Q)) :- !, memberchk(Q-Ws, V), memberchk(W, Ws).
eval(_, _, bot) :- !, fail.
eval(M, W, imp(A, B)) :- !, ( eval(M, W, A) -> eval(M, W, B) ; true ).
eval(M, W, p(A)) :- !, M = model(_, R, _, _), member(V-W, R), eval(M, V, A), !.
eval(M, W, f(A)) :- !, M = model(_, R, _, _), member(W-V, R), eval(M, V, A), !.
eval(M, W, g(A)) :- !, M = model(_, R, _, _), forall(member(W-V, R), eval(M, V, A)).
eval(M, W, h(A)) :- !, M = model(_, R, _, _), forall(member(V-W, R), eval(M, V, A)).
eval(M, W, and(A, B)) :- !, eval(M, W, A), eval(M, W, B).
eval(M, W, or(A, B)) :- !, ( eval(M, W, A) -> true ; eval(M, W, B) ).

% the model checker: every condition of the frame, read on the finite model
frame_ok(F, model(Ws, R, _, _)) :-
    (   fhas(F, trans) -> trans_closure(R, RC), RC == R ; true ),
    (   fhas(F, refl) -> forall(member(X, Ws), memberchk(X-X, R)) ; true ),
    (   fhas(F, sym) -> forall(member(X-Y, R), memberchk(Y-X, R)) ; true ),
    (   fhas(F, eucl)
    ->  forall(( member(X-Y, R), member(X-Z, R) ), memberchk(Y-Z, R))
    ;   true ),
    (   fhas(F, conn)
    ->  forall(( member(X, Ws), member(Y, Ws), X \== Y ),
               ( memberchk(X-Y, R) ; memberchk(Y-X, R) ))
    ;   true ),
    (   strict_linear(F) -> \+ member(W-W, R) ; true ),
    (   fhas(F, ser_r) -> forall(member(X, Ws), memberchk(X-_, R)) ; true ),
    (   fhas(F, ser_l) -> forall(member(X, Ws), memberchk(_-X, R)) ; true ),
    (   fhas(F, dens)
    ->  forall(member(X-Y, R), ( member(X-Z, R), memberchk(Z-Y, R) ))
    ;   true ).

verify_countermodel(Frame, M, Prems, Concl) :-
    frame_ok(Frame, M),
    (   fhas(Frame, conn) -> acyclic_rels(Prems) ; true ),
    forall(member(P, Prems), holds(M, P)),
    \+ holds(M, Concl).

% the relational premisses can be realized in a strict order (bulldozing)
acyclic_rels(Prems) :-
    findall(A-B, member(rel(A, B), Prems), E0), sort(E0, E),
    trans_closure(E, EC),
    \+ member(X-X, EC).

% =========================================================================
% 5. PROOF SEARCH in N(Kt) (+ trans<, conn<, ∧I_TL)
% =========================================================================
% Proof terms:
%   prem(C)                  open premiss (C = lf(L,F) or rel(A,B))
%   asm(C, N)                assumption discharged by the rule marked N
%   lemma(Name, C, Proof)    a proved lemma used as a premiss
%   rule(R, C, Premisses, Marks)   Marks = [] or [N]
%   R in impI, impE, botE, andI, andI_TL, andE1, andE2, pI, fI,
%        pE(C), fE(C), trans, conn(A,B),
%        geo(Name, Instance)  a relational rule of the table geo_rule/2 (5a)
%
% Context: c(Hyps, Rels, Used, Hist, Opts)
%   Hyps = [h(L, F, Proof)], Rels = [r(A, B, Proof)]

% The search is bounded by max_depth(N) and by inferences(N) (default 30
% million): a failing search with ser_R, ser_L or dens< creates new points
% and can otherwise run for a very long time. When the inference bound is
% reached, nkt_prove/4 fails and nkt_limit_reached/0 succeeds.
nkt_prove(Prems, Concl, Opts0, Proof) :-
    normalize_opts(Opts0, Opts, _),
    option(inferences(Lim), Opts, 30000000),
    nb_setval(nkt_limit, false),
    call_with_inference_limit(nkt_prove_(Prems, Concl, Opts, P), Lim, R), !,
    (   R == inference_limit_exceeded
    ->  nb_setval(nkt_limit, true), fail
    ;   Proof = P
    ).

nkt_limit_reached :- nb_current(nkt_limit, true).

nkt_prove_(Prems, Concl, Opts, Proof) :-
    option(max_depth(Max), Opts, 30),
    flag(nkt_mark, _, 1),
    ctx_init(Prems, Opts, C0),
    add_lemmas(Opts, Prems, C0, C1),
    between(1, Max, D),
    prove(Concl, C1, D, P0), !,
    clean_proof(P0, P1),
    (   option(trans_place(use), Opts, low) == use
    ->  Proof = P1
    ;   lower_trans(P1, P2), clean_proof(P2, Proof)
    ).

ctx_init(Prems, Opts, C) :-
    foldl(add_prem, Prems, c([], [], [], [], Opts), C).

add_prem(lf(L, F), c(H, R, U, Hi, O), c(H1, R, U, Hi, O)) :-
    add_hyp(L, F, prem(lf(L, F)), H, H1).
add_prem(rel(A, B), c(H, R, U, Hi, O), c(H, R1, U, Hi, O)) :-
    add_rel(A, B, prem(rel(A, B)), R, R1).

add_lemmas(Opts, Prems, C0, C) :-
    findall(S, member(lemma(S), Opts), Ss),
    foldl(add_lemma(Prems, Opts), Ss, C0-1, C-_).

add_lemma(Prems, Opts, S, C0-I, C-I1) :-
    nkt_parse_lf(S, lf(L, F)),
    exclude([X]>>(X = lemma(_) ; X == tl), Opts, Opts1),   % lemmas: sound rules only
    (   nkt_prove(Prems, lf(L, F), Opts1, PL)
    ->  true
    ;   format('Lemma ~w could not be proved.~n', [S]), fail
    ),
    ( I == 1 -> format(atom(Name), 'Δ~w', [L]) ; format(atom(Name), 'Δ~w~w', [L, I]) ),
    C0 = c(H, R, U, Hi, O),
    add_hyp(L, F, lemma(Name, lf(L, F), PL), H, H1),
    C = c(H1, R, U, Hi, O),
    I1 is I + 1.

add_hyp(L, F, _, H, H) :- memberchk(h(L, F, _), H), !.
add_hyp(L, F, P, H0, H) :-
    append(H0, [h(L, F, P)], H1),
    (   is_and(F, A, B)
    ->  add_hyp(L, A, rule(andE1, lf(L, A), [P], []), H1, H2),
        add_hyp(L, B, rule(andE2, lf(L, B), [P], []), H2, H)
    ;   H = H1
    ).

add_rel(A, B, _, R, R) :- memberchk(r(A, B, _), R), !.
add_rel(A, B, P, R, [r(A, B, P)|R]).

new_mark(N) :- flag(nkt_mark, N, N + 1).

ctx_labels(G, c(H, R, _, _, _), Ls) :-
    findall(L, member(h(L, _, _), H), L1),
    findall(L, (member(r(A, B, _), R), (L = A ; L = B)), L2),
    ( G = lf(GL, _) -> L3 = [GL] ; L3 = [] ),
    append([L1, L2, L3], L4), sort(L4, Ls).

concl(prem(C), C).
concl(asm(C, _), C).
concl(lemma(_, C, _), C).
concl(rule(_, C, _, _), C).

has_opt(c(_, _, _, _, O), X) :- memberchk(X, O).

% loop check: the same goal with the same hypotheses on the same branch
prove(G, C0, D, P) :-
    D > 0, D1 is D - 1,
    ge_saturate(C0, C),
    C = c(H, R, U, Hist, O),
    findall(L-F, member(h(L, F, _), H), K1), msort(K1, K1s),
    findall(A-B, member(r(A, B, _), R), K2), msort(K2, K2s),
    Key = k(G, K1s, K2s),
    \+ memberchk(Key, Hist),
    prove1(G, c(H, R, U, [Key|Hist], O), D1, P).

% GE / HE applied forward along the available relations
ge_saturate(c(H0, R, U, Hi, O), C) :-
    (   member(h(L, T, PH), H0),
        (   T = g(A), member(r(L, Y, PR), R), Rule = gE
        ;   T = h(A), member(r(Y, L, PR), R), Rule = hE
        ),
        \+ memberchk(h(Y, A, _), H0)
    ->  add_hyp(Y, A, rule(Rule, lf(Y, A), [PH, PR], []), H0, H1),
        ge_saturate(c(H1, R, U, Hi, O), C)
    ;   C = c(H0, R, U, Hi, O)
    ).

% axiom
prove1(lf(L, F), c(H, _, _, _, _), _, P) :- memberchk(h(L, F, P), H), !.
prove1(gbot, c(H, _, _, _, _), _, P) :- memberchk(h(_, bot, P), H), !.
% ∧I (∧I_TL if allowed)
prove1(lf(L, F), C, D, P) :- is_and(F, A, B), !, and_intro(L, A, B, C, D, P).
% →I (invertible)
prove1(lf(L, imp(A, B)), C, D, rule(impI, lf(L, imp(A, B)), [P], [N])) :-
    B \== bot, !,
    new_mark(N), assume(lf(L, A), N, C, C1),
    prove(lf(L, B), C1, D, P).
prove1(lf(L, imp(A, bot)), C, D, rule(impI, lf(L, imp(A, bot)), [P], [N])) :- !,
    new_mark(N), assume(lf(L, A), N, C, C1),
    prove(lf(L, bot), C1, D, P).
% GI / HI (invertible): fresh label
prove1(lf(L, g(A)), C, D, rule(gI(X), lf(L, g(A)), [P], [N])) :- !,
    ctx_labels(lf(L, g(A)), C, Ls), fresh_label(Ls, X),
    new_mark(N), assume(rel(L, X), N, C, C1),
    prove(lf(X, A), C1, D, P).
prove1(lf(L, h(A)), C, D, rule(hI(X), lf(L, h(A)), [P], [N])) :- !,
    ctx_labels(lf(L, h(A)), C, Ls), fresh_label(Ls, X),
    new_mark(N), assume(rel(X, L), N, C, C1),
    prove(lf(X, A), C1, D, P).
% L : ⊥  -- ⊥ at any label, then ⊥E to L
prove1(lf(L, bot), C, D, P) :- !,
    prove(gbot, C, D, P0), relabel_bot(P0, L, P).
% eager PE / FE (invertible)
prove1(G, C, D, P) :-
    unused_tense_hyp(C, h(L, T, PH)), !,
    tense_elim(G, h(L, T, PH), C, D, P).
% eager ∨E (invertible): one mark for the two branches
prove1(G, C, D, P) :-
    unused_or_hyp(C, h(L, A, B, PH)), !,
    or_elim(G, h(L, A, B, PH), C, D, P).
% ⊥: elimination of an implication ending in ⊥
prove1(gbot, C, D, P) :- !,
    (   C = c(H, _, _, _, _),
        member(h(Y, F, PH), H), \+ is_and(F, _, _),
        chain(F, As, bot), As \== [],
        prove_all(Y, As, C, D, PAs),
        build_impE(PH, Y, F, As, PAs, P)
    ;   has_opt(C, tl), tl_clash(C, P)
    ;   forward_impE(C, D, P)
    ;   has_opt(C, trans), trans_step(gbot, C, D, P)
    ;   geo_step(gbot, C, D, P)
    ;   has_opt(C, conn), conn_rule(gbot, C, D, P)
    ).

prove1(lf(L, F), C, D, P) :-
    (   F = p(A), rel_avail(C, X, L, Path), Wrap = past
    ;   F = f(A), rel_avail(C, L, X, Path), Wrap = fut
    ),
    prove(lf(X, A), C, D, PA),
    C = c(_, R, _, _, _),
    chain_build(Path, R, RelP, Ws),
    (   Wrap == past -> In = rule(pI, lf(L, F), [PA, RelP], [])
    ;   In = rule(fI, lf(L, F), [PA, RelP], [])
    ),
    wrap_trans(Ws, In, P).
prove1(lf(L, F), C, D, P) :-
    C = c(H, _, _, _, _),
    member(h(L, G, PH), H), \+ is_and(G, _, _),
    chain(G, As, F), As \== [],
    prove_all(L, As, C, D, PAs),
    build_impE(PH, L, G, As, PAs, P).
% ∨I1, ∨I2
prove1(lf(L, or(A, B)), C, D, rule(orI1, lf(L, or(A, B)), [P], [])) :-
    prove(lf(L, A), C, D, P).
prove1(lf(L, or(A, B)), C, D, rule(orI2, lf(L, or(A, B)), [P], [])) :-
    prove(lf(L, B), C, D, P).
prove1(lf(L, F), C, D, P) :-
    has_opt(C, trans), trans_step(lf(L, F), C, D, P).
prove1(lf(L, F), C, D, P) :-
    geo_step(lf(L, F), C, D, P).
prove1(lf(L, F), C, D, P) :-
    C = c(H, _, _, _, _),
    (   memberchk(h(L, imp(F, bot), _), H)
    ->  prove(gbot, C, D, PB),                 % L : ¬F available: ex falso
        P = rule(botE, lf(L, F), [PB], [])
    ;   new_mark(N), assume(lf(L, imp(F, bot)), N, C, C1),
        prove(gbot, C1, D, PB),                % classical ⊥E
        P = rule(botE, lf(L, F), [PB], [N])
    ).
prove1(lf(L, F), C, D, P) :-
    has_opt(C, conn), conn_rule(lf(L, F), C, D, P).

% →E forwards, towards ⊥: from a hypothesis y : A1 → ... → An → B whose
% head B is neither ⊥ nor an implication and is not yet a hypothesis,
% prove the Ai, add y : B (proved by →E) and go on towards ⊥. This is
% what a hypothesis ¬A → B (A ∨ B) needs when B is P C or F C: B is then
% eliminated by PE or FE. Without this step, ⊥ was sought only from the
% hypotheses ending in ⊥.
forward_impE(C, D, P) :-
    C = c(H, R, U, Hi, O),
    member(h(Y, F, PH), H), \+ is_and(F, _, _),
    chain(F, As, B), As \== [],
    B \== bot, B \= imp(_, _),
    \+ memberchk(h(Y, B, _), H),
    prove_all(Y, As, C, D, PAs),
    build_impE(PH, Y, F, As, PAs, PB),
    add_hyp(Y, B, PB, H, H1),
    prove(gbot, c(H1, R, U, Hi, O), D, P).

% trans< as a general step: from a < b and b < c, assume a < c and go on
% Only when the new relation a < c yields a new consequence by GE or HE:
% chains needed by PI and FI are built by rel_avail/4.
trans_step(G, C, D, rule(trans, Concl, [R1, R2, Sub], [N])) :-
    C = c(H, R, _, _, _),
    member(r(A, B, R1), R), member(r(B, Cc, R2), R),
    A \== Cc, \+ memberchk(r(A, Cc, _), R),
    (   member(h(A, g(F), _), H), \+ memberchk(h(Cc, F, _), H)
    ;   member(h(Cc, h(F), _), H), \+ memberchk(h(A, F, _), H)
    ), !,
    new_mark(N), assume(rel(A, Cc), N, C, C1),
    prove(G, C1, D, Sub),
    uses_mark(Sub, N),
    concl(Sub, Concl).

% With ∧I_TL: y : A and z : ¬A at different labels give y : A ∧ ¬A,
% hence y : ⊥ by ∧E and →E.
tl_clash(c(H, _, _, _, _), P) :-
    member(h(Y, A, PA), H), A \== bot,
    member(h(Z, imp(A, bot), PN), H), Z \== Y, !,
    and_f(A, imp(A, bot), AN),
    Conj = rule(andI_TL, lf(Y, AN), [PA, PN], []),
    P = rule(impE, lf(Y, bot),
             [rule(andE2, lf(Y, imp(A, bot)), [Conj], []),
              rule(andE1, lf(Y, A), [Conj], [])], []).
% ---- 5a. relational rules as data -----------------------------------------
% geo_rule(Name, r(Vars, Fresh, Premisses, Branches)): from the relational
% premisses, and from a derivation of the conclusion in each branch under
% the relational assumptions of that branch (discharged), conclude it.
% The labels in Fresh are eigenlabels: they occur neither in the
% conclusion nor in an open assumption other than the discharged ones.
% Volpe, section 4.2.3: ser_R, ser_L (unbounded time), dens< (dense time).
% The modal systems add refl, sym and eucl (Simpson 1994, Viganò 2000:
% relational rules with discharged assumptions); ser_R is the rule of D,
% and trans< that of 4. The search, the checker and the renderers read
% only this table.

geo_rule(ser_r, r([A, B], [B], [], [[rel(A, B)]])).
geo_rule(ser_l, r([A, B], [A], [], [[rel(A, B)]])).
geo_rule(dens, r([A, B, Z], [Z], [rel(A, B)], [[rel(A, Z), rel(Z, B)]])).
geo_rule(refl, r([A], [], [], [[rel(A, A)]])).
geo_rule(sym, r([A, B], [], [rel(A, B)], [[rel(B, A)]])).
geo_rule(eucl, r([A, B, C], [], [rel(A, B), rel(A, C)], [[rel(B, C)]])).

% Lookup by name only, then unification: with several bound arguments,
% SWI-Prolog 10 may index on another argument than the name and leave a
% choicepoint.
geo(Name, Vars, Fresh, Prems, Branches) :-
    geo_rule(Name, Def), !,
    Def = r(Vars, Fresh, Prems, Branches).

% when to try a relational rule (the rule must be among the options)
%   ser_R at L: L has no successor, and the goal is L : F... or there is a
%   hypothesis L : G...; ser_L symmetrically; dens< on A < B: the goal is
%   A : F... or B : P..., or there is A : GG... or B : HH...
geo_trigger(G, C, ser_r, [L, _]) :-
    C = c(H, R, U, _, _),
    (   G = lf(L, f(_)) ; member(h(L, g(_), _), H) ),
    \+ member(r(L, _, _), R), \+ memberchk(geo(ser_r, L), U).
geo_trigger(G, C, ser_l, [_, L]) :-
    C = c(H, R, U, _, _),
    (   G = lf(L, p(_)) ; member(h(L, h(_), _), H) ),
    \+ member(r(_, L, _), R), \+ memberchk(geo(ser_l, L), U).
geo_trigger(G, C, dens, [A, B, _]) :-
    C = c(H, R, U, _, _),
    member(r(A, B, _), R), A \== B,
    \+ memberchk(geo(dens, A, B), U),
    (   G = lf(A, f(_)) ; G = lf(B, p(_))
    ;   member(h(A, g(g(_)), _), H) ; member(h(B, h(h(_)), _), H)
    ).

% refl at L, sym on A < B, eucl on A < B, A < C: the new relation gives a
% new consequence by GE (□E) at its source, or the goal is F... (◇...) there
geo_trigger(G, C, refl, [L]) :-
    C = c(H, R, U, _, _),
    (   G = lf(L, f(_)) ; member(h(L, g(_), _), H) ),
    \+ member(r(L, L, _), R), \+ memberchk(geo(refl, L), U).
geo_trigger(G, C, sym, [A, B]) :-
    C = c(H, R, U, _, _),
    member(r(A, B, _), R), A \== B,
    \+ member(r(B, A, _), R), \+ memberchk(geo(sym, A, B), U),
    (   G = lf(B, f(_)) ; member(h(B, g(_), _), H) ).
geo_trigger(G, C, eucl, [A, B, Cc]) :-
    C = c(H, R, U, _, _),
    member(r(A, B, _), R), member(r(A, Cc, _), R),
    \+ member(r(B, Cc, _), R), \+ memberchk(geo(eucl, B, Cc), U),
    (   G = lf(B, f(_)) ; member(h(B, g(_), _), H) ).

geo_used(ser_r, [L, _], geo(ser_r, L)).
geo_used(refl, [L], geo(refl, L)).
geo_used(sym, [A, B], geo(sym, A, B)).
geo_used(eucl, [_, B, C], geo(eucl, B, C)).
geo_used(ser_l, [_, L], geo(ser_l, L)).
geo_used(dens, [A, B, _], geo(dens, A, B)).

% at most geo_max(N) applications on a branch (default 4) of the rules that
% create points (ser_R, ser_L, dens<), which could do so without end
geo_step(G, C, D, rule(geo(Name, Inst), Concl, Ps, [N])) :-
    C = c(_, _, U0, _, O),
    option(geo_max(GMax), O, 4),
    aggregate_all(count, ( member(X, U0), X =.. [geo, Nm|_],
                           memberchk(Nm, [ser_r, ser_l, dens]) ), NG), NG < GMax,
    member(Name, [refl, sym, eucl, ser_r, ser_l, dens]), memberchk(Name, O),
    geo(Name, Inst, Fresh, Prems, Branches),
    geo_trigger(G, C, Name, Inst),
    ctx_labels(G, C, Ls0),
    foldl([X, L0, L1]>>( fresh_label(L0, X), L1 = [X|L0] ), Fresh, Ls0, _),
    C = c(H, R, U, Hi, O),
    geo_used(Name, Inst, Used0), Used1 = [Used0],
    maplist({R}/[rel(A, B), PR]>>memberchk(r(A, B, PR), R), Prems, PPs),
    new_mark(N),
    (   G = gbot -> G1 = gbot ; G1 = G ),
    Inst = [Base|_],
    append(Used1, U, U1),
    maplist({N,H,R,U1,Hi,O,G1,D,Base}/[Br, Sub]>>( foldl({N}/[Atom, Ci0, Ci]>>assume(Atom, N, Ci0, Ci), Br,
                               c(H, R, U1, Hi, O), Cb),
                         prove(G1, Cb, D, Sub0),
                         (   G1 == gbot -> relabel_bot(Sub0, Base, Sub) ; Sub = Sub0 ),
                         uses_mark(Sub, N) ),
            Branches, Subs),
    Subs = [S1|_], concl(S1, Concl),
    forall(member(Sb, Subs), concl(Sb, Concl)),
    append(PPs, Subs, Ps).

% atomic, P- and F-goals
assume(lf(L, F), N, c(H, R, U, Hi, O), c(H1, R, U, Hi, O)) :-
    add_hyp(L, F, asm(lf(L, F), N), H, H1).
assume(rel(A, B), N, c(H, R, U, Hi, O), c(H, R1, U, Hi, O)) :-
    add_rel(A, B, asm(rel(A, B), N), R, R1).

relabel_bot(P0, L, P) :-
    concl(P0, lf(Y, bot)),
    (   Y == L -> P = P0 ; P = rule(botE, lf(L, bot), [P0], []) ).

and_intro(L, A, B, C, D, rule(R, lf(L, F), [PA, PB], [])) :-
    and_f(A, B, F),
    (   has_opt(C, tl)
    ->  ctx_labels(lf(L, F), C, Ls0), exclude(==(L), Ls0, Ls1), Ls = [L|Ls1],
        member(Y, Ls), prove(lf(Y, A), C, D, PA),
        member(Z, Ls), prove(lf(Z, B), C, D, PB),
        (   Y == L, Z == L -> R = andI ; R = andI_TL )
    ;   prove(lf(L, A), C, D, PA), prove(lf(L, B), C, D, PB), R = andI
    ).

chain(F, [], F).
chain(imp(A, B), [A|As], H) :- chain(B, As, H).

prove_all(_, [], _, _, []).
prove_all(L, [A|As], C, D, [P|Ps]) :- prove(lf(L, A), C, D, P), prove_all(L, As, C, D, Ps).

build_impE(P, _, _, [], [], P).
build_impE(P0, L, imp(A, B), [A|As], [PA|PAs], P) :-
    build_impE(rule(impE, lf(L, B), [P0, PA], []), L, B, As, PAs, P).

unused_tense_hyp(c(H, _, U, _, _), h(L, T, P)) :-
    member(h(L, T, P), H), ( T = p(_) ; T = f(_) ),
    \+ memberchk(L-T, U).

unused_or_hyp(c(H, _, U, _, _), h(L, A, B, P)) :-
    member(h(L, or(A, B), P), H),
    \+ memberchk(L-or(A, B), U).

or_elim(G, h(L, A, B, PH), C, D, P) :-
    new_mark(N),
    C = c(H, R, U, Hi, O),
    C0 = c(H, R, [L-or(A, B)|U], Hi, O),
    assume(lf(L, A), N, C0, C1), prove(G, C1, D, S1a),
    assume(lf(L, B), N, C0, C2), prove(G, C2, D, S2a),
    (   G == gbot
    ->  relabel_bot(S1a, L, S1), relabel_bot(S2a, L, S2)
    ;   S1 = S1a, S2 = S2a
    ),
    concl(S1, Concl),
    (   \+ uses_mark(S1, N) -> P = S1
    ;   \+ uses_mark(S2, N) -> P = S2
    ;   P = rule(orE, Concl, [PH, S1, S2], [N])
    ).

tense_elim(G, h(L, T, PH), C, D, P) :-
    ctx_labels(G, C, Ls), fresh_label(Ls, X),
    new_mark(N),
    C = c(H, R, U, Hi, O),
    C0 = c(H, R, [L-T|U], Hi, O),
    (   T = p(A) -> Rel = rel(X, L), RN = pE(X)
    ;   T = f(A), Rel = rel(L, X), RN = fE(X)
    ),
    assume(lf(X, A), N, C0, C1), assume(Rel, N, C1, C2),
    prove(G, C2, D, Sub0),
    concl(Sub0, lf(Y, _)),
    (   Y == X -> Sub = rule(botE, lf(L, bot), [Sub0], []) ; Sub = Sub0 ),
    concl(Sub, Concl),
    (   uses_mark(Sub, N)
    ->  P = rule(RN, Concl, [PH, Sub], [N])
    ;   P = Sub
    ).

% relation X < Y available, directly or (with trans<) by a chain
rel_avail(c(_, R, _, _, _), X, Y, [X, Y]) :- member(r(X, Y, _), R).
rel_avail(C, X, Y, Path) :-
    has_opt(C, trans), C = c(_, R, _, _, _),
    ( var(X) -> member(r(X, _, _), R) ; true ),
    rel_path(X, Y, R, [X], Path0),
    length(Path0, Len), Len > 2,
    Path = Path0.

rel_path(X, Y, R, Vis, [X|Rest]) :-
    member(r(X, Z, _), R), \+ memberchk(Z, Vis),
    (   Y = Z, Rest = [Z]
    ;   rel_path(Z, Y, R, [Z|Vis], Rest)
    ).

chain_build([A, B], R, P, []) :- !, memberchk(r(A, B, P), R).
chain_build([A, B, C|T], R, P, [tw(R1, R2, N)|Ws]) :-
    memberchk(r(A, B, R1), R), memberchk(r(B, C, R2), R),
    new_mark(N),
    chain_build([A, C|T], [r(A, C, asm(rel(A, C), N))|R], P, Ws).

wrap_trans([], P, P).
wrap_trans([tw(R1, R2, N)|Ws], In, rule(trans, C, [R1, R2, P1], [N])) :-
    wrap_trans(Ws, In, P1), concl(P1, C).

% conn<:  from a : B, and G derived from [b : B], from [a < b], from [b < a].
%
% Used as the identification of two points S and T that are not comparable
% (even with trans<). The goal G is proved (i) with S < T, (ii) with T < S,
% and (iii) in the case S = T, where every hypothesis at S is also assumed
% at T and every hypothesis at T also at S. Each transported formula is one
% application of conn<, whose branches (i) and (ii) reuse the proofs found
% once (weakening). In case (iii), a goal T : A is first proved at S and
% transported by a last conn< (premiss S : A, branch [T : A]): this is
% Volpe's own way (CONN_R, proof of theorem 4.7), and how the relations of
% S are put to use for T. Only if that fails are the hypotheses
% themselves transported.
conn_rule(G0, C, D, P) :-
    C = c(H, R, U, Hi, O),
    ctx_labels(G0, C, Ls),
    findall(X-Y, member(r(X, Y, _), R), E0), sort(E0, E), trans_closure(E, EC),
    member(S, Ls), member(T, Ls), S @< T,
    \+ memberchk(S-T, EC), \+ memberchk(T-S, EC),
    \+ memberchk(merged(S, T), U),
    findall(t(S, T, F, PF), ( member(h(S, F, PF), H), F \== bot, \+ memberchk(h(T, F, _), H) ), Fst),
    findall(t(T, S, F, PF), ( member(h(T, F, PF), H), F \== bot, \+ memberchk(h(S, F, _), H) ), Fts),
    \+ ( Fst == [], Fts == [] ),
    (   G0 = gbot -> G = lf(T, bot) ; G = G0 ),
    C0 = c(H, R, [merged(S, T)|U], Hi, O),
    new_mark(M2), assume(rel(S, T), M2, C0, C2), prove(G, C2, D, PST),
    new_mark(M3), assume(rel(T, S), M3, C0, C3), prove(G, C3, D, PTS),
    % transport one way first, the other way next, both ways last
    (   Fst \== [], Moves = Fst
    ;   Fts \== [], Moves = Fts
    ;   Fst \== [], Fts \== [], append(Fst, Fts, Moves)
    ),
    foldl([t(Fr, To, F, PF), Ms0-Ci0, [m(Fr, To, F, PF, N)|Ms0]-Ci]>>
              ( new_mark(N), assume(lf(To, F), N, Ci0, Ci) ),
          Moves, []-C0, MsRev-Ceq),
    (   G = lf(GL, GF), GF \== bot, ( GL == T -> Oth = S ; GL == S -> Oth = T ),
        prove(lf(Oth, GF), Ceq, D, PO),
        new_mark(Ng),
        conn_layer(m(Oth, GL, GF, PO, Ng), S, T, G, asm(lf(GL, GF), Ng), PST-M2, PTS-M3, Peq)
    ;   prove(G, Ceq, D, Peq)
    ),
    foldl({S,T,G,PST,M2,PTS,M3}/[Mv, In, Out]>>conn_layer(Mv, S, T, G, In, PST-M2, PTS-M3, Out), MsRev, Peq, P).

% one application of conn(From, To) transporting From : F, around Inner
conn_layer(m(Fr, To, _F, PF, N), S, T, G, Inner, PST-M2, PTS-M3, P) :-
    (   uses_mark(Inner, N)
    ->  rename_mark(M2, N, PST, B2), rename_mark(M3, N, PTS, B3),
        (   Fr == S, To == T            % branches [T:F], [S<T], [T<S]
        ->  P = rule(conn(S, T), G, [PF, Inner, B2, B3], [N])
        ;   P = rule(conn(T, S), G, [PF, Inner, B3, B2], [N])   % [S:F], [T<S], [S<T]
        )
    ;   P = Inner
    ).

% =========================================================================
% 6. POST-PROCESSING: drop vacuous marks, renumber marks from the root
% =========================================================================

% -------------------------------------------------------------------------
% lower_trans(+Proof, -Proof1): every application of trans< is moved down
% the proof as far as its two relational premisses remain available, i.e.
% until the rule that discharges one of them (or the root). This is the
% placement chosen for presentation (trans< just above
% the FE that discharges x < t). Two applications that discharge the same
% relation and meet on the way down are merged.

lower_trans(P, P1) :-
    float_trans(P, Ws, Core),
    wrap_ws(Ws, Core, P1).

float_trans(prem(C), [], prem(C)).
float_trans(asm(C, N), [], asm(C, N)).
float_trans(lemma(Nm, C, P), [], lemma(Nm, C, P)).
float_trans(rule(trans, _, [R1, R2, Sub], [N]), [tw(R1, R2, N)|Ws], Core) :- !,
    float_trans(Sub, Ws, Core).
float_trans(rule(trans, _, [_, _, Sub], []), Ws, Core) :- !,
    float_trans(Sub, Ws, Core).
float_trans(rule(R, C, Ps, Ms), Pass, Node) :-
    maplist(float_prem(Ms), Ps, Ps1, Passes),
    append(Passes, Pass0),
    merge_ws(Pass0, Pass, Renames),
    foldl(rename_mark_pair, Renames, rule(R, C, Ps1, Ms), Node).

float_prem(Ms, P, P1, Pass) :-
    float_trans(P, Ws, Core),
    split_ws(Ws, Ms, Blocked, Pass),
    wrap_ws(Blocked, Core, P1).

% a wrapper is blocked here if one of its premisses is discharged by this
% rule, or depends on a blocked wrapper
split_ws([], _, [], []).
split_ws([W|Ws], B, Bl, Pa) :-
    W = tw(R1, R2, N),
    (   ( leaf_mark(R1, M) , memberchk(M, B) ; leaf_mark(R2, M), memberchk(M, B) )
    ->  Bl = [W|Bl1], split_ws(Ws, [N|B], Bl1, Pa)
    ;   Pa = [W|Pa1], split_ws(Ws, B, Bl, Pa1)
    ).

leaf_mark(asm(_, M), M).

wrap_ws([], C, C).
wrap_ws([tw(R1, R2, N)|Ws], Core, rule(trans, Concl, [R1, R2, Inner], [N])) :-
    wrap_ws(Ws, Core, Inner), concl(Inner, Concl).

merge_ws([], [], []).
merge_ws([W|Ws], Out, Ren) :-
    W = tw(R1, R2, N),
    concl(R1, rel(A, _)), concl(R2, rel(_, C)),
    partition({A,C}/[tw(S1, S2, _)]>>( concl(S1, rel(A, _)), concl(S2, rel(_, C)) ), Ws, Same, Rest),
    findall(N2-N, member(tw(_, _, N2), Same), Ren1),
    merge_ws(Rest, Out1, Ren2),
    Out = [W|Out1], append(Ren1, Ren2, Ren).

rename_mark_pair(Old-New, P0, P) :- rename_mark(Old, New, P0, P).

rename_mark(O, N, asm(C, M), asm(C, M1)) :- !, ( M == O -> M1 = N ; M1 = M ).
rename_mark(O, N, rule(R, C, Ps, Ms), rule(R, C, Ps1, Ms)) :- !,
    maplist(rename_mark(O, N), Ps, Ps1).
rename_mark(_, _, P, P).

uses_mark(asm(_, N), M) :- N == M, !.
uses_mark(rule(_, _, Ps, _), M) :- member(P, Ps), uses_mark(P, M), !.

clean_proof(P0, P) :-
    drop_vacuous(P0, P1),
    collect_marks(P1, Ms00, []),
    list_to_set(Ms00, Ms0),
    numlist_map(Ms0, 1, Map),
    renumber(P1, Map, P).

drop_vacuous(prem(C), prem(C)).
drop_vacuous(asm(C, N), asm(C, N)).
drop_vacuous(lemma(Nm, C, P0), lemma(Nm, C, P)) :- clean_proof(P0, P).
drop_vacuous(rule(R, C, Ps0, Ms0), rule(R, C, Ps, Ms)) :-
    maplist(drop_vacuous, Ps0, Ps),
    include({Ps}/[M]>>(member(Q, Ps), uses_mark(Q, M)), Ms0, Ms).

collect_marks(prem(_), L, L).
collect_marks(asm(_, _), L, L).
collect_marks(lemma(_, _, _), L, L).
collect_marks(rule(_, _, Ps, Ms), L0, L) :-
    append(Ms, L1, L0),
    foldl([P, A0, A]>>collect_marks(P, A0, A), Ps, L1, L).

% collect_marks builds a difference list in pre-order (root first)
numlist_map(Ms, I, Map) :- numlist_map_(Ms, I, Map).
numlist_map_([], _, []).
numlist_map_([M|Ms], I, [M-I|Map]) :- I1 is I + 1, numlist_map_(Ms, I1, Map).

renumber(prem(C), _, prem(C)).
renumber(lemma(N, C, P), _, lemma(N, C, P)).
renumber(asm(C, N), Map, asm(C, N1)) :- memberchk(N-N1, Map).
renumber(rule(R, C, Ps0, Ms0), Map, rule(R, C, Ps, Ms)) :-
    maplist({Map}/[M, M1]>>memberchk(M-M1, Map), Ms0, Ms),
    maplist({Map}/[P0, P1]>>renumber(P0, Map, P1), Ps0, Ps).

% =========================================================================
% 7. INDEPENDENT PROOF CHECKER
% =========================================================================
% nkt_check(+Proof, +Premisses, +Opts): every rule application is correct,
% the side conditions of PE/FE hold, all marks are discharged, and the
% open assumptions are among the premisses.

nkt_check(Proof, Prems, Opts0) :-
    normalize_opts(Opts0, Opts, _),
    check(Proof, Opts, _, Open),
    forall(member(X, Open),
           ( X = prem(C), memberchk(C, Prems) )).

check(prem(C), _, C, [prem(C)]).
check(asm(C, N), _, C, [asm(C, N)]).
check(lemma(_, C, P), O, C, Open) :- check(P, O, C, Open).
check(rule(R, C, Ps, Ms), O, C, Open) :-
    maplist({O}/[P, Ci, Oi]>>check(P, O, Ci, Oi), Ps, Cs, Opens),
    (   rule_ok(R, C, Cs, Ms, O, Opens, Open)
    ->  true
    ;   format('Checker: incorrect application of ~w with conclusion ~w~n', [R, C]),
        fail
    ).

rule_ok(impI, lf(L, imp(A, B)), [lf(L, B)], Ms, _, [O1], Open) :-
    discharge(O1, Ms, [lf(L, A)], Open).
rule_ok(impE, lf(L, B), [lf(L, imp(A, B)), lf(L, A)], [], _, [O1, O2], Open) :-
    append(O1, O2, Open).
rule_ok(botE, lf(L, A), [lf(_, bot)], Ms, _, [O1], Open) :-
    discharge(O1, Ms, [lf(L, imp(A, bot))], Open).
rule_ok(andI, lf(L, F), [lf(L, A), lf(L, B)], [], _, [O1, O2], Open) :-
    is_and(F, A, B), append(O1, O2, Open).
rule_ok(andI_TL, lf(_, F), [lf(_, A), lf(_, B)], [], O, [O1, O2], Open) :-
    memberchk(tl, O), is_and(F, A, B), append(O1, O2, Open).
rule_ok(andE1, lf(L, A), [lf(L, F)], [], _, [O1], O1) :- is_and(F, A, _).
rule_ok(orI1, lf(L, or(A, _)), [lf(L, A)], [], _, [O1], O1).
rule_ok(orI2, lf(L, or(_, B)), [lf(L, B)], [], _, [O1], O1).
rule_ok(orE, C, [lf(L, or(A, B)), C, C], Ms, _, [O1, O2, O3], Open) :-
    discharge(O2, Ms, [lf(L, A)], R2),
    discharge(O3, Ms, [lf(L, B)], R3),
    append([O1, R2, R3], Open).
rule_ok(andE2, lf(L, B), [lf(L, F)], [], _, [O1], O1) :- is_and(F, _, B).
rule_ok(pI, lf(L, p(A)), [lf(X, A), rel(X, L)], [], _, [O1, O2], Open) :-
    append(O1, O2, Open).
rule_ok(fI, lf(L, f(A)), [lf(X, A), rel(L, X)], [], _, [O1, O2], Open) :-
    append(O1, O2, Open).
rule_ok(pE(X), lf(Y, G), [lf(B, p(A)), lf(Y, G)], Ms, _, [O1, O2], Open) :-
    X \== B, X \== Y,
    discharge(O2, Ms, [lf(X, A), rel(X, B)], O2r),
    \+ label_in_open(X, O1), \+ label_in_open(X, O2r),
    append(O1, O2r, Open).
rule_ok(fE(X), lf(Y, G), [lf(B, f(A)), lf(Y, G)], Ms, _, [O1, O2], Open) :-
    X \== B, X \== Y,
    discharge(O2, Ms, [lf(X, A), rel(B, X)], O2r),
    \+ label_in_open(X, O1), \+ label_in_open(X, O2r),
    append(O1, O2r, Open).
rule_ok(gI(X), lf(L, g(A)), [lf(X, A)], Ms, _, [O1], Open) :-
    X \== L, discharge(O1, Ms, [rel(L, X)], Open), \+ label_in_open(X, Open).
rule_ok(hI(X), lf(L, h(A)), [lf(X, A)], Ms, _, [O1], Open) :-
    X \== L, discharge(O1, Ms, [rel(X, L)], Open), \+ label_in_open(X, Open).
rule_ok(gE, lf(Y, A), [lf(L, g(A)), rel(L, Y)], [], _, [O1, O2], Open) :-
    append(O1, O2, Open).
rule_ok(hE, lf(Y, A), [lf(L, h(A)), rel(Y, L)], [], _, [O1, O2], Open) :-
    append(O1, O2, Open).
% derived rules of the strict Fitch presentation (see strict_proof/2)
rule_ok(boxT, lf(L, A), [lf(L, g(A))], [], O, [O1], O1) :- memberchk(refl, O).
rule_ok(diaT, lf(L, f(A)), [lf(L, A)], [], O, [O1], O1) :- memberchk(refl, O).
rule_ok(posE(X), lf(B, f(C)), [lf(B, f(A)), lf(X, C)], Ms, _, [O1, O2], Open) :-
    X \== B,
    discharge(O2, Ms, [lf(X, A), rel(B, X)], O2r),
    \+ label_in_open(X, O1), \+ label_in_open(X, O2r),
    append(O1, O2r, Open).
rule_ok(box4, lf(Y, g(A)), [lf(L, g(A)), rel(L, Y)], [], O, [O1, O2], Open) :-
    memberchk(trans, O), append(O1, O2, Open).
rule_ok(trans, C, [rel(A, B), rel(B, D), C], Ms, O, [O1, O2, O3], Open) :-
    ( memberchk(trans, O) ; memberchk(conn, O) ),
    discharge(O3, Ms, [rel(A, D)], O3r),
    append([O1, O2, O3r], Open).
rule_ok(conn(A, B), C, [lf(A, BF), C, C, C], Ms, O, [O1, O2, O3, O4], Open) :-
    memberchk(conn, O),
    discharge(O2, Ms, [lf(B, BF)], O2r),
    discharge(O3, Ms, [rel(A, B)], O3r),
    discharge(O4, Ms, [rel(B, A)], O4r),
    append([O1, O2r, O3r, O4r], Open).

rule_ok(geo(Name, Inst), C, Cs, Ms, O, Opens, Open) :-
    memberchk(Name, O),
    geo(Name, Inst, Fresh, Prems, Branches),
    ground(Inst),
    length(Prems, NP), length(PCs, NP), append(PCs, BCs, Cs), PCs == Prems,
    length(Branches, NB), length(BCs, NB), forall(member(X, BCs), X == C),
    length(POs, NP), append(POs, BOs, Opens),
    maplist({Ms}/[BO, Br, Rest]>>discharge(BO, Ms, Br, Rest), BOs, Branches, Rests),
    append(POs, PO), append(Rests, BR),
    append(PO, BR, Open),
    exclude({Fresh}/[V]>>memberchk(V, Fresh), Inst, NonFresh),
    forall(member(X, Fresh),
           ( \+ ( member(Y, NonFresh), Y == X ),
             \+ item_mentions(C, X),
             \+ label_in_open(X, Open) )),
    is_set(Inst).

discharge(Open, [], _, Open).
discharge(Open, [N], Allowed, Rest) :-
    forall(member(asm(X, M), Open), ( M \== N ; memberchk(X, Allowed) )),
    exclude({N}/[asm(_, M)]>>(M == N), Open, Rest).

label_in_open(X, Open) :-
    member(A, Open), ( A = prem(C) ; A = asm(C, _) ),
    item_mentions(C, X), !.

item_mentions(lf(L, _), X) :- L == X.
item_mentions(rel(A, B), X) :- ( A == X ; B == X ).

% =========================================================================
% 8. RENDERING: text trees and bussproofs
% =========================================================================

% PI, GE, ... ; □I, ◇E, ... in the modal language
rule_name(M, R, N) :- tense_rule(R, O, X), !,
    tense_op(M, O, OD),
    (   M == latex -> format(atom(N), '~w\\mathrm{~w}', [OD, X]) ; atom_concat(OD, X, N) ).
rule_name(M, trans, N) :- modal, !, ( M == latex -> N = '\\mathrm{trans}' ; N = trans ).
rule_name(text, impI, '→I').
rule_name(text, impE, '→E').
rule_name(text, botE, '⊥E').
rule_name(text, andI, '∧I').
rule_name(text, andI_TL, '∧I_TL').
rule_name(text, andE1, '∧E1').
rule_name(text, andE2, '∧E2').
rule_name(text, orI1, '∨I1').
rule_name(text, orI2, '∨I2').
rule_name(text, orE, '∨E').
rule_name(text, trans, 'trans<').
rule_name(text, conn(_, _), 'conn<').
rule_name(M, geo(Name, _), S) :- geo_name(M, Name, S).
rule_name(text, diaT, '◇I, refl').
rule_name(text, boxT, '□E, refl').
rule_name(latex, diaT, '{\\Diamond}\\mathrm{I},\\ \\mathrm{refl}').
rule_name(latex, boxT, '{\\Box}\\mathrm{E},\\ \\mathrm{refl}').
rule_name(latex, impI, '{\\to}\\mathrm{I}').
rule_name(latex, impE, '{\\to}\\mathrm{E}').
rule_name(latex, botE, '{\\bot}\\mathrm{E}').
rule_name(latex, andI, '{\\land}\\mathrm{I}').
rule_name(latex, andI_TL, '{\\land}\\mathrm{I}_{TL}').
rule_name(latex, andE1, '{\\land}\\mathrm{E}_1').
rule_name(latex, andE2, '{\\land}\\mathrm{E}_2').
rule_name(latex, orI1, '{\\lor}\\mathrm{I}_1').
rule_name(latex, orI2, '{\\lor}\\mathrm{I}_2').
rule_name(latex, orE, '{\\lor}\\mathrm{E}').
rule_name(latex, trans, '\\mathrm{trans}_<').
rule_name(latex, conn(_, _), '\\mathrm{conn}_<').

% in the modal language ser_R is the rule ser of D
geo_name(M, ser_r, S) :- modal, !, ( M == text -> S = ser ; M == latex -> S = '\\mathrm{ser}' ; S = ser ).
geo_name(text, refl, refl).
geo_name(text, sym, sym).
geo_name(text, eucl, eucl).
geo_name(latex, refl, '\\mathrm{refl}').
geo_name(latex, sym, '\\mathrm{sym}').
geo_name(latex, eucl, '\\mathrm{eucl}').
geo_name(fitch, refl, refl).
geo_name(fitch, sym, sym).
geo_name(fitch, eucl, eucl).
geo_name(text, ser_r, 'ser_R').
geo_name(text, ser_l, 'ser_L').
geo_name(text, dens, 'dens<').
geo_name(latex, ser_r, '\\mathrm{ser}_R').
geo_name(latex, ser_l, '\\mathrm{ser}_L').
geo_name(latex, dens, '\\mathrm{dens}_<').
geo_name(fitch, ser_r, 'ser$_R$').
geo_name(fitch, ser_l, 'ser$_L$').
geo_name(fitch, dens, 'dens$_<$').

rule_label(M, R, Ms, S) :-
    rule_name(M, R, N),
    (   Ms = [K], M == latex -> format(atom(S), '~w,\\ ~w', [N, K])
    ;   Ms = [K] -> format(atom(S), '~w, ~w', [N, K])
    ;   S = N ).

% tree_view(+P0, -P): in the modal language, the tree shows refl as in
% G4m (L◇→ refl): a refl whose assumption w R w only serves ◇I (or □E)
% at w is not displayed as an assumption discharged by a repeated line,
% but as the rule ◇I, refl (□E, refl), i.e. diaT (boxT). The proof was
% checked before display; diaT and boxT are accepted by the checker.
% As in the Fitch presentation, a node whose conclusion is already derived
% below it from no more assumptions is replaced by that derivation.
tree_view(P0, P) :- ( modal -> refl_proof(P0, P) ; P = P0 ).

refl_proof(rule(R, C, Ps0, Ms), P) :- !,
    maplist(refl_proof, Ps0, Ps),
    refl_node(rule(R, C, Ps, Ms), P).
refl_proof(lemma(N, C, P0), lemma(N, C, P)) :- !, refl_proof(P0, P).
refl_proof(P, P).

refl_node(rule(geo(refl, [A]), C, [Sub0], [M]), P) :- !,
    rw_refl(Sub0, A, M, Sub),
    (   mark_used(Sub, M) -> P = rule(geo(refl, [A]), C, [Sub], [M]) ; P = Sub ).
refl_node(P0, P) :- shortcut(P0, P).          % a detour made useless: drop it

% ---- text ------------------------------------------------------------------

nkt_text(P0) :-
    tree_view(P0, P),
    text_block(P, Lines),
    forall(member(L, Lines), (write('    '), write(L), nl)).

sup(N, S) :-
    number_codes(N, Ds),
    maplist([D, C]>>( nth0(I, `0123456789`, D),
                      nth0(I, ['⁰','¹','²','³','⁴','⁵','⁶','⁷','⁸','⁹'], C) ), Ds, Cs),
    atomic_list_concat(Cs, S).

text_block(prem(C), [S]) :- fmt_item(text, C, S).
text_block(asm(C, N), [S]) :-
    fmt_item(text, C, S0), sup(N, Sup), format(atom(S), '[~w]~w', [S0, Sup]).
text_block(lemma(Nm, C, _), [S1, S]) :-
    fmt_item(text, C, S), atom_length(S, W), atom_length(Nm, NW),
    Pad is max(0, (W - NW) // 2), pad_left(Nm, Pad, S1).
text_block(rule(R, C, Ps, Ms), Lines) :-
    maplist(text_block, Ps, Bs),
    hcat(Bs, Top),
    fmt_item(text, C, CS),
    rule_label(text, R, Ms, Lab),
    block_width(Top, TW), atom_length(CS, CW),
    LW is max(TW, CW),
    OffT is (LW - TW) // 2, OffC is (LW - CW) // 2,
    maplist({OffT}/[L0, L1]>>pad_left(L0, OffT, L1), Top, Top1),
    length(Dashes, LW), maplist(=('─'), Dashes), atomic_list_concat(Dashes, DL),
    format(atom(RuleLine), '~w ~w', [DL, Lab]),
    pad_left(CS, OffC, CL),
    append(Top1, [RuleLine, CL], Lines0),
    normalize_block(Lines0, Lines).

pad_left(S, N, S1) :-
    length(Sp, N), maplist(=(' '), Sp), atomic_list_concat(Sp, P),
    atom_concat(P, S, S1).

block_width(Lines, W) :-
    foldl([L, W0, W1]>>(atom_length(L, N), W1 is max(W0, N)), Lines, 0, W).

normalize_block(Lines, Out) :-
    block_width(Lines, W),
    maplist({W}/[L, L1]>>pad_right(L, W, L1), Lines, Out).

pad_right(S, W, S1) :-
    atom_length(S, N), K is max(1, W - N),
    length(Sp, K), maplist(=(' '), Sp), atomic_list_concat(Sp, P),
    atom_concat(S, P, S1).

hcat([B], B1) :- !, normalize_block(B, B1).
hcat(Bs, Out) :-
    maplist(normalize_block, Bs, Bs1),
    maplist(length, Bs1, Hs), max_list(Hs, H),
    maplist(raise(H), Bs1, Bs2),
    transpose_rows(Bs2, Rows),
    maplist([Row, L]>>atomic_list_concat(Row, '   ', L), Rows, Out).

raise(H, B, B1) :-
    length(B, N), K is H - N,
    B = [L|_], atom_length(L, W),
    length(Sp, W), maplist(=(' '), Sp), atomic_list_concat(Sp, Blank),
    length(Ex, K), maplist(=(Blank), Ex),
    append(Ex, B, B1).

transpose_rows([B|Bs], Rows) :-
    length(B, H), numlist(1, H, Is),
    maplist({B,Bs}/[I, Row]>>maplist({I}/[Bk, X]>>nth1(I, Bk, X), [B|Bs], Row), Is, Rows).

% ---- bussproofs -----------------------------------------------------------

nkt_latex(P) :-
    nkt_latex_string(P, S), write(S).

nkt_latex_string(P0, S) :-
    tree_view(P0, P),
    with_output_to(string(S0), (writeln('\\begin{prooftree}'), buss(P), writeln('\\end{prooftree}'))),
    S = S0.

buss(prem(C)) :-
    fmt_item(latex, C, S), format('\\AxiomC{$~w$}~n', [S]).
buss(asm(C, N)) :-
    fmt_item(latex, C, S), format('\\AxiomC{$[~w]^{~w}$}~n', [S, N]).
buss(lemma(Nm, C, _)) :-
    fmt_item(latex, C, S), lemma_tex(Nm, NT),
    format('\\AxiomC{$~w$}~n\\noLine~n\\UnaryInfC{$~w$}~n', [NT, S]).
buss(rule(R, C, Ps, Ms)) :-
    maplist(buss, Ps),
    rule_label(latex, R, Ms, Lab),
    fmt_item(latex, C, S),
    length(Ps, N), infc(N, Inf),
    format('\\RightLabel{$\\scriptstyle ~w$}~n\\~w{$~w$}~n', [Lab, Inf, S]).

lemma_tex(Nm, T) :- sub_atom(Nm, 0, 1, A, _), sub_atom(Nm, 1, A, 0, I),
    format(atom(T), '\\Delta_{~w}', [I]).

infc(1, 'UnaryInfC').
infc(2, 'BinaryInfC').
infc(3, 'TrinaryInfC').
infc(4, 'QuaternaryInfC').
infc(5, 'QuinaryInfC').

% =========================================================================
% 8a. FITCH STYLE (Klüwer's fitch.sty, as in G4+)
% =========================================================================
% A proof tree is linearized into numbered lines. Subproofs are opened
% for the rules that discharge assumptions: →I, ⊥E (with discharge),
% GI, HI (hypothesis b < c, eigenlabel c flagged \boxed{c}), PE, FE (two
% hypotheses c : A and c < b / b < c, c flagged), trans< and conn<.
% A formula already available in scope is not derived again.
%
% Line: fl(Num, Depth, Role, Item, Flag, Just)
%   Role = plain | hyp | hyp_first | hyp_mid | hyp_last
%   Flag = none | Label         Just = pr | as | j(Rule, Refs)
%   Refs: line numbers N or ranges I-J

% In the modal language the Fitch proof is shown in Fitch's own style
% (Symbolic Logic, 1952, sections 11-12), with the worlds kept as labels:
% the subproof of □I, of ◇E and of ser is a strict subproof, marked □ in
% the margin, whose flag is its world; the relation to that world is
% implicit. □E along that relation is Fitch's reiteration into a strict
% subproof (R□: □A outside, A inside); with trans, □A is reiterated as □A
% (R4, Fitch's own reiteration, S4); with refl, □A gives A at the same
% world (□E, Fitch's nec elim) and A gives ◇A (◇I, Fitch's pos int).
% Option fitch(labelled) keeps the labelled presentation.
nkt_fitch_lines(Prems, Proof0, Lines) :-
    (   strict_style -> strict_proof(Proof0, Proof) ; Proof = Proof0 ),
    length(Prems, NP),
    numlist_roles(NP, Roles),
    foldl(fl_premiss, Prems, Roles, s(1, [], []), S1),
    fl_proof(Proof, 1, S1, s(_, Rev, _), _),
    reverse(Rev, Lines).

strict_style :- modal, \+ nb_current(nkt_fitch_style, labelled).

with_fitch_style(Opts, G) :-
    (   option(fitch(labelled), Opts) -> St = labelled ; St = strict ),
    setup_call_cleanup(nb_setval(nkt_fitch_style, St), G, nb_delete(nkt_fitch_style)).

% strict_proof(+P0, -P): rewrite the derivation, bottom-up, so that the
% relational assumptions of refl and trans disappear where they only serve
% □E (and ◇I for refl). The result is checked by the same checker, with the
% rules boxT, diaT (refl) and box4 (trans).
strict_proof(rule(R, C, Ps0, Ms), P) :- !,
    maplist(strict_proof, Ps0, Ps),
    strict_node(rule(R, C, Ps, Ms), P).
strict_proof(lemma(N, C, P0), lemma(N, C, P)) :- !, strict_proof(P0, P).
strict_proof(P, P).

strict_node(rule(geo(refl, [A]), C, [Sub0], [M]), P) :- !,
    rw_refl(Sub0, A, M, Sub),
    (   mark_used(Sub, M) -> P = rule(geo(refl, [A]), C, [Sub], [M]) ; P = Sub ).
strict_node(rule(trans, C, [P1, P2, Sub0], [M]), P) :- !,
    rw_trans(Sub0, M, P1, P2, Sub),
    (   mark_used(Sub, M) -> P = rule(trans, C, [P1, P2, Sub], [M]) ; P = Sub ).
% Fitch's pos elim (12.3): ◇A and a strict subproof from A to C give ◇C.
% A ◇E whose subproof ends by ◇I from its own world loses that ◇I.
strict_node(rule(fE(X), lf(B, f(C)), [Maj, Sub], Ms), P) :-
    Sub = rule(fI, lf(B, f(C)), [Q, asm(rel(B, X1), M)], []), X1 == X,
    memberchk(M, Ms), !,
    P = rule(posE(X), lf(B, f(C)), [Maj, Q], Ms).
strict_node(P0, P) :- shortcut(P0, P).

% after the rewriting, a node may have below it a derivation of its own
% conclusion from no more assumptions (in 4: □A reiterated as □A into the
% strict subproof already gives the □A that □I would give): use it.
shortcut(P0, P) :-
    P0 = rule(_, C, Ps, _),
    open_marks(P0, O0),
    member(P1, Ps), sub_term(Q, P1), compound(Q), ( Q = rule(_, _, _, _) ; Q = asm(_, _) ),
    concl(Q, C1), C1 == C,
    open_marks(Q, OQ), forall(member(M, OQ), memberchk(M, O0)), !,
    P = Q.
shortcut(P, P).

mark_used(T, M) :- sub_term(S, T), compound(S), S = asm(_, M0), M0 == M, !.

rw_refl(rule(R, C, Ps0, Ms), A, M, P) :- !,
    maplist({A,M}/[X, Y]>>rw_refl(X, A, M, Y), Ps0, Ps),
    (   R == gE, Ps = [Pb, asm(rel(A, A), M1)], M1 == M
    ->  P = rule(boxT, C, [Pb], [])
    ;   R == fI, Ps = [Px, asm(rel(A, A), M1)], M1 == M
    ->  P = rule(diaT, C, [Px], [])
    ;   P = rule(R, C, Ps, Ms)
    ).
rw_refl(lemma(N, C, P0), A, M, lemma(N, C, P)) :- !, rw_refl(P0, A, M, P).
rw_refl(P, _, _, P).

rw_trans(rule(R, C, Ps0, Ms), M, P1, P2, P) :- !,
    maplist({M,P1,P2}/[X, Y]>>rw_trans(X, M, P1, P2, Y), Ps0, Ps),
    (   memberchk(R, [gE, box4]), Ps = [Pb, asm(rel(_, _), M1)], M1 == M
    ->  concl(Pb, lf(_, G)), concl(P1, rel(_, B)),
        P = rule(R, C, [rule(box4, lf(B, G), [Pb, P1], []), P2], [])
    ;   P = rule(R, C, Ps, Ms)
    ).
rw_trans(lemma(N, C, P0), M, P1, P2, lemma(N, C, P)) :- !, rw_trans(P0, M, P1, P2, P).
rw_trans(P, _, _, _, P).

numlist_roles(0, []) :- !.
numlist_roles(1, [hyp]) :- !.
numlist_roles(N, [hyp_first|Rs]) :- N1 is N - 2, length(M, N1), maplist(=(hyp_mid), M), append(M, [hyp_last], Rs).

fl_premiss(C, Role, S0, S) :-
    fl_emit(1, Role, C, none, pr, S0, S1, N),
    fl_add(C, N, S1, S).

% state: s(NextNumber, ReversedLines, Ctx); Ctx = [av(Item, Line)] visible lines
fl_emit(D, Role, Item, Flag, Just, s(N, Rev, X), s(N1, [fl(N, D, Role, Item, Flag, Just)|Rev], X), N) :-
    N1 is N + 1.

fl_add(C, L, s(N, R, Ctx), s(N, R, [av(C, L)|Ctx])).

fl_proof(P, _, S, S, L) :-
    concl(P, C), S = s(_, _, Ctx), memberchk(av(C, L), Ctx), !.
fl_proof(lemma(_, _, P), D, S0, S, L) :- !,
    fl_proof(P, D, S0, S, L).
fl_proof(prem(C), D, S0, S, L) :- !,             % premiss not listed: show it
    fl_emit(D, plain, C, none, pr, S0, S1, L), fl_add(C, L, S1, S).
fl_proof(asm(C, _), D, S0, S, L) :- !,
    fl_emit(D, plain, C, none, as, S0, S1, L), fl_add(C, L, S1, S).
fl_proof(rule(R, C, Ps, Ms), D, S0, S, L) :-
    fl_rule(R, C, Ps, Ms, D, S0, S1, Refs0),
    strict_just(R, Ps, S1, Refs0, R1, Refs),
    fl_emit(D, plain, C, none, j(R1, Refs), S1, S2, L),
    fl_add(C, L, S2, S).

% rules with a subproof
fl_rule(impI, lf(L, imp(A, _)), [Sub], Ms, D, S0, S, [I-J]) :- !,
    fl_sub([lf(L, A)-none], Ms, [], Sub, D, S0, S, I-J).
fl_rule(botE, lf(L, A), [Sub], [M], D, S0, S, [I-J]) :- !,
    fl_sub([lf(L, imp(A, bot))-none], [M], [], Sub, D, S0, S, I-J).
fl_rule(gI(X), lf(L, _), [Sub], Ms, D, S0, S, [I-J]) :- strict_style, !,
    fl_sub([none-box(X), hidden(rel(L, X))-none], Ms, [X], Sub, D, S0, S, I-J).
fl_rule(gI(X), lf(L, _), [Sub], Ms, D, S0, S, [I-J]) :- !,
    fl_sub([rel(L, X)-X], Ms, [X], Sub, D, S0, S, I-J).
fl_rule(hI(X), lf(L, _), [Sub], Ms, D, S0, S, [I-J]) :- !,
    fl_sub([rel(X, L)-X], Ms, [X], Sub, D, S0, S, I-J).
fl_rule(pE(X), _, [Maj, Sub], Ms, D, S0, S, [K, I-J]) :- !,
    fl_proof(Maj, D, S0, S1, K),
    concl(Maj, lf(B, p(A))),
    fl_sub([lf(X, A)-X, rel(X, B)-none], Ms, [X], Sub, D, S1, S, I-J).
fl_rule(posE(X), _, [Maj, Sub], Ms, D, S0, S, [K, I-J]) :- !,
    fl_rule(fE(X), _, [Maj, Sub], Ms, D, S0, S, [K, I-J]).
fl_rule(fE(X), _, [Maj, Sub], Ms, D, S0, S, [K, I-J]) :- !,
    fl_proof(Maj, D, S0, S1, K),
    concl(Maj, lf(B, f(A))),
    (   strict_style -> Hs = [lf(X, A)-box(X), hidden(rel(B, X))-none]
    ;   Hs = [lf(X, A)-X, rel(B, X)-none]
    ),
    fl_sub(Hs, Ms, [X], Sub, D, S1, S, I-J).
fl_rule(orE, _, [Maj, Sub1, Sub2], Ms, D, S0, S, [K, I1-J1, I2-J2]) :- !,
    fl_proof(Maj, D, S0, S1, K),
    concl(Maj, lf(L, or(A, B))),
    % what either branch can derive outside them comes first, so that
    % nothing stands between the two subproofs
    hoist_cands(Sub1, Ms, [], C1), hoist_cands(Sub2, Ms, [], C2), append(C1, C2, Cs),
    fl_prems(Cs, D, S1, S1h, _),
    fl_sub([lf(L, A)-none], Ms, [], Sub1, D, S1h, S2, I1-J1),
    fl_sub([lf(L, B)-none], Ms, [], Sub2, D, S2, S, I2-J2).
fl_rule(trans, _, [R1, R2, Sub], Ms, D, S0, S, [K1, K2, I-J]) :- !,
    fl_proof(R1, D, S0, S1, K1),
    fl_proof(R2, D, S1, S2, K2),
    concl(R1, rel(A, _)), concl(R2, rel(_, C)),
    fl_sub([rel(A, C)-none], Ms, [], Sub, D, S2, S, I-J).
fl_rule(conn(A, B), _, [PB, P1, P2, P3], Ms, D, S0, S, [K, I1-J1, I2-J2, I3-J3]) :- !,
    fl_proof(PB, D, S0, S1, K),
    concl(PB, lf(A, BF)),
    fl_sub([lf(B, BF)-none], Ms, [], P1, D, S1, S2, I1-J1),
    fl_sub([rel(A, B)-none], Ms, [], P2, D, S2, S3, I2-J2),
    fl_sub([rel(B, A)-none], Ms, [], P3, D, S3, S, I3-J3).
fl_rule(geo(Name, Inst), _, Ps, Ms, D, S0, S, Refs) :- !,
    geo(Name, Inst, Fresh, Prems, Branches),
    length(Prems, NP), length(PPs, NP), append(PPs, BPs, Ps),
    fl_prems(PPs, D, S0, S1, Ks),
    foldl({Fresh,Ms,D}/[Br, Sub, Sa-Ra, Sb-Rb]>>( geo_hyps(Br, Fresh, Hs0), strict_hyps(Hs0, Hs),
                                     fl_sub(Hs, Ms, Fresh, Sub, D, Sa, Sb, IJ),
                                     append(Ra, [IJ], Rb) ),
          Branches, BPs, S1-[], S-Rs),
    append(Ks, Rs, Refs).
% rules without discharge
fl_rule(_, _, Ps, _, D, S0, S, Refs) :-
    fl_prems(Ps, D, S0, S, Refs).

% a relational branch to a fresh world (ser) is a strict subproof too
strict_hyps([rel(A, X)-X], [none-box(X), hidden(rel(A, X))-none]) :- strict_style, X \== none, !.
strict_hyps(Hs, Hs).

% □E, ◇I and R4 along the implicit relation of a strict subproof: the
% relation is not cited, and □E is the reiteration R□
strict_just(R, Ps, s(_, _, Ctx), Refs0, R1, Refs) :-
    strict_style,
    memberchk(R, [gE, fI, box4]),
    Ps = [_, PR], concl(PR, Rel), memberchk(av(strict(Rel), _), Ctx), !,
    Refs0 = [K|_], Refs = [K],
    (   R == gE -> R1 = reitK ; R1 = R ).
strict_just(R, _, _, Refs, R, Refs).

fl_prems([], _, S, S, []).
fl_prems([P|Ps], D, S0, S, [L|Ls]) :-
    fl_proof(P, D, S0, S1, L),
    fl_prems(Ps, D, S1, S, Ls).

% Open a subproof with hypotheses Hs (Item-Flag) discharged by marks Ms
% (eigenlabels Eig). Every part of Sub that depends neither on these
% hypotheses nor on any assumption opened inside Sub, and does not mention
% an eigenlabel of Sub, is derived first, at the outer level.
fl_sub(Hs, Ms, Eig, Sub, D, S0, S, I-J) :-
    hoist_cands(Sub, Ms, Eig, Cs),
    fl_prems(Cs, D, S0, S1, _),
    S1 = s(_, _, Ctx1),
    D1 is D + 1,
    exclude([hidden(_)-_]>>true, Hs, Shown),
    length(Shown, NH), numlist_roles(NH, Roles),
    fl_hyps(Hs, Roles, D1, S1, S2, Ns),
    Ns = [I|_],
    fl_proof(Sub, D1, S2, S3, K),
    (   K >= I -> J = K, S4 = S3
    ;   concl(Sub, C), fl_emit(D1, plain, C, none, j(reit, [K]), S3, S4, J)
    ),
    S4 = s(Nx, Rev, _), S = s(Nx, Rev, Ctx1).

% the first hypothesis that mentions an eigenlabel carries its flag
geo_hyps(Atoms, Fresh, Hs) :-
    foldl({Fresh}/[A, H0-F0, H1-F1]>>( member(X, Fresh), \+ memberchk(X, F0), item_mentions(A, X)
                               -> append(H0, [A-X], H1), F1 = [X|F0]
                               ;  append(H0, [A-none], H1), F1 = F0 ),
          Atoms, []-[], Hs-_).

fl_hyps([], [], _, S, S, []).
fl_hyps([hidden(H)-_|Hs], Rs, D, S0, S, Ns) :- !,     % implicit: cited by the line above
    S0 = s(N0, _, _), N is N0 - 1,
    fl_add(H, N, S0, S1), fl_add(strict(H), N, S1, S2),
    fl_hyps(Hs, Rs, D, S2, S, Ns).
fl_hyps([H-F|Hs], [R|Rs], D, S0, S, [N|Ns]) :-
    fl_emit(D, R, H, F, as, S0, S1, N),
    fl_add(H, N, S1, S2),
    fl_hyps(Hs, Rs, D, S2, S, Ns).

hoist_cands(rule(R, C, Ps, Ms2), Ms, Ls, Cs) :- !,
    (   open_marks(rule(R, C, Ps, Ms2), O),
        \+ ( member(M, O), memberchk(M, Ms) ),
        node_labels(rule(R, C, Ps, Ms2), NL),
        \+ ( member(X, NL), memberchk(X, Ls) )
    ->  Cs = [rule(R, C, Ps, Ms2)]
    ;   (   eig_label(R, E) -> Ls1 = [E|Ls]
        ;   R = geo(Nm, Inst), geo(Nm, Inst, Fr, _, _) -> append(Fr, Ls, Ls1)
        ;   Ls1 = Ls
        ),
        append(Ms2, Ms, Ms1),
        foldl({Ms1,Ls1}/[P, A0, A]>>( hoist_cands(P, Ms1, Ls1, C1), append(A0, C1, A) ), Ps, [], Cs)
    ).
hoist_cands(_, _, _, []).

eig_label(pE(X), X).
eig_label(fE(X), X).
eig_label(posE(X), X).
eig_label(gI(X), X).
eig_label(hI(X), X).

open_marks(asm(_, M), [M]) :- !.
open_marks(rule(_, _, Ps, Ms), O) :- !,
    foldl([P, A0, A]>>( open_marks(P, O1), append(A0, O1, A) ), Ps, [], O0),
    exclude({Ms}/[M]>>memberchk(M, Ms), O0, O).
open_marks(_, []).

node_labels(P, Ls) :-
    findall(L, ( sub_term(T, P), ( T = lf(L, _) ; T = rel(L, _) ; T = rel(_, L) ) ), Ls0),
    sort(Ls0, Ls).

% ---- justifications ------------------------------------------------------

fitch_rule(latex, impI, '$ \\to I $').
fitch_rule(latex, impE, '$ \\to E $').
fitch_rule(latex, botE, '$ \\bot E $').
fitch_rule(latex, andI, '$ \\land I $').
fitch_rule(latex, andI_TL, '$ \\land I_{TL} $').
fitch_rule(latex, andE1, '$ \\land E $').
fitch_rule(latex, andE2, '$ \\land E $').
fitch_rule(latex, orI1, '$ \\lor I $').
fitch_rule(latex, orI2, '$ \\lor I $').
fitch_rule(latex, orE, '$ \\lor E $').
fitch_rule(latex, reit, 'R').
fitch_rule(_, trans, trans) :- modal, !.
fitch_rule(latex, reitK, 'R$_{\\Box}$').
fitch_rule(latex, box4, 'R$_4$').
fitch_rule(latex, boxT, '$\\Box $E').
fitch_rule(latex, diaT, '$\\Diamond $I').
fitch_rule(text, reitK, 'R□').
fitch_rule(text, box4, 'R4').
fitch_rule(text, boxT, '□E').
fitch_rule(text, diaT, '◇I').
fitch_rule(latex, posE(_), '$\\Diamond $E').
fitch_rule(text, posE(_), '◇E').
fitch_rule(latex, trans, 'trans$_<$').
fitch_rule(latex, conn(_, _), 'conn$_<$').
fitch_rule(latex, geo(N, _), S) :- geo_name(fitch, N, S).
fitch_rule(text, impI, '→I').
fitch_rule(text, impE, '→E').
fitch_rule(text, botE, '⊥E').
fitch_rule(text, andI, '∧I').
fitch_rule(text, andI_TL, '∧I_TL').
fitch_rule(text, andE1, '∧E').
fitch_rule(text, andE2, '∧E').
fitch_rule(text, orI1, '∨I').
fitch_rule(text, orI2, '∨I').
fitch_rule(text, orE, '∨E').
fitch_rule(text, reit, 'R').
fitch_rule(text, trans, 'trans<').
fitch_rule(text, conn(_, _), 'conn<').
fitch_rule(text, geo(N, _), S) :- geo_name(text, N, S).
fitch_rule(M, R, N) :-
    tense_rule(R, O, X), !,
    (   modal
    ->  (   M == latex -> tense_op(latex, O, OD), format(atom(N), '$~w$~w', [OD, X])
        ;   tense_op(text, O, OD), atom_concat(OD, X, N)
        )
    ;   M == latex -> format(atom(N), '$\\mathbf{~w}$~w', [O, X])
    ;   M == html  -> format(atom(N), '<b>~w</b>~w', [O, X])
    ;   atom_concat(O, X, N)
    ).
fitch_rule(html, R, N) :- fitch_rule(text, R, N).

tense_rule(pI, 'P', 'I').
tense_rule(fI, 'F', 'I').
tense_rule(pE(_), 'P', 'E').
tense_rule(fE(_), 'F', 'E').
tense_rule(gI(_), 'G', 'I').
tense_rule(hI(_), 'H', 'I').
tense_rule(gE, 'G', 'E').
tense_rule(hE, 'H', 'E').

fl_item(_, none, '') :- !.
fl_item(M, I, S) :- fmt_item(M, I, S).

fitch_just(_, pr, 'PR') :- !.
fitch_just(_, as, 'AS') :- !.
fitch_just(M, j(R, Refs), S) :-
    memberchk(R, [diaT, boxT]), !,                % ◇I 2, refl  /  □E 2, refl
    fitch_rule(M, R, RN),
    maplist([X, T]>>( X = I-J -> format(atom(T), '~w-~w', [I, J]) ; T = X ), Refs, Ts),
    atomic_list_concat(Ts, ',', RS),
    format(atom(S), '~w ~w, refl', [RN, RS]).
fitch_just(M, j(R, Refs), S) :-
    fitch_rule(M, R, RN),
    maplist([X, T]>>( X = I-J -> format(atom(T), '~w-~w', [I, J]) ; T = X ), Refs, Ts),
    atomic_list_concat(Ts, ',', RS),
    format(atom(S), '~w ~w', [RN, RS]).

% ---- LaTeX (fitch.sty by J. W. Klüwer) -----------------------------------

nkt_fitch_latex(Prems, Proof) :-
    nkt_fitch_lines(Prems, Proof, Lines),
    writeln('\\begin{fitch}'),
    forall(member(L, Lines), fitch_latex_line(L)),
    writeln('\\end{fitch}').

nkt_fitch_latex_string(Prems, Proof, S) :-
    with_output_to(string(S), nkt_fitch_latex(Prems, Proof)).

fitch_latex_line(fl(_, D, Role, Item, Flag, Just)) :-
    fitch_prefix(D, Role, Pre0),
    (   Flag = box(_), sub_atom(Pre0, B, _, 0, '\\fh ')   % strict subproof: □ in the margin
    ->  sub_atom(Pre0, 0, B, _, P1), atom_concat(P1, '\\fitchmodalh{\\Box} ', Pre)
    ;   Pre = Pre0
    ),
    fl_item(latex, Item, IS),
    (   Flag == none -> FS = ''
    ;   Flag = box(X) -> latex_escape(X, FE), format(atom(FS), '\\boxed{~w}\\, ', [FE])
    ;   latex_escape(Flag, FE), format(atom(FS), '\\boxed{~w}\\, ', [FE]) ),
    fitch_just(latex, Just, JS),
    format('~w~w~w & ~w\\\\~n', [Pre, FS, IS, JS]).

fitch_prefix(D, Role, Pre) :-
    (   Role == plain -> K = D ; K is D - 1 ),
    length(L, K), maplist(=('\\fa '), L), atomic_list_concat(L, P0),
    role_cmd(Role, C), atom_concat(P0, C, Pre).

role_cmd(plain, '').
role_cmd(hyp, '\\fh ').
role_cmd(hyp_first, '\\fa ').
role_cmd(hyp_mid, '\\fa ').
role_cmd(hyp_last, '\\fj ').

% ---- HTML (for the web page: MathJax has no fitch.sty) ---------------------

nkt_fitch_html_string(Prems, Proof, S) :-
    nkt_fitch_lines(Prems, Proof, Lines),
    foldl([fl(_, D, _, I, Fg, _), W0, W1]>>( fl_item(text, I, T), atom_length(T, TL),
                                              ( Fg == none -> FW = 0 ; FW = 2 ),
                                              W1 is max(W0, D + 0.62 * TL + FW) ), Lines, 0, Wmax),
    Col is ceiling(Wmax + 6),
    with_output_to(string(S),
        ( format('<div class="fitch" style="--jcol:~wem">~n', [Col]),
          forall(member(L, Lines), fitch_html_line(L)),
          writeln('</div>') )).

fitch_html_line(fl(N, D, Role, Item, Flag, Just)) :-
    (   Role == plain -> K = D ; K is D - 1 ),
    length(B, K), maplist(=('<span class="fb"></span>'), B), atomic_list_concat(B, Bars),
    (   memberchk(Role, [hyp, hyp_last]) -> Cls = 'ff fhyp'
    ;   Role == plain -> Cls = 'ff'
    ;   Cls = 'ff fh0'
    ),
    fl_item(latex, Item, IS),
    (   Flag == none -> FS = ''
    ;   Flag = box(X) -> format(atom(FS), '<span class="fw">$~w$</span> ', [X])
    ;   format(atom(FS), '<span class="fw">$~w$</span> ', [Flag]) ),
    fitch_just(html, Just, JS),
    (   Role == plain -> Open = ''
    ;   Flag = box(_) -> Open = '<span class="fmod">□</span><span class="fb"></span>'
    ;   Open = '<span class="fb"></span>' ),
    format('<div class="fl"><span class="fn">~w</span>~w~w<span class="~w">~w$~w$</span><span class="fj">~w</span></div>~n',
           [N, Bars, Open, Cls, FS, IS, JS]).

% ---- text ----------------------------------------------------------------

nkt_fitch_text(Prems, Proof) :-
    nkt_fitch_lines(Prems, Proof, Lines),
    forall(member(L, Lines), fitch_text_line(L)).

fitch_text_line(fl(N, D, Role, Item, Flag, Just)) :-
    D0 is D - 1, length(B0, D0), maplist(=('│ '), B0), atomic_list_concat(B0, Bars0),
    (   Flag = box(_)                       % □ in the margin of a strict subproof
    ->  ( sub_atom(Bars0, 0, _, 1, BarsM) -> true ; BarsM = '' ), atomic_list_concat([BarsM, '□│ '], Bars)
    ;   atom_concat(Bars0, '│ ', Bars)
    ),
    fl_item(text, Item, IS),
    (   Flag == none -> FS = '' ; Flag = box(X) -> format(atom(FS), '[~w] ', [X]) ; format(atom(FS), '[~w] ', [Flag]) ),
    fitch_just(text, Just, JS),
    format(atom(Body), '~w~w~w', [Bars, FS, IS]),
    pad_right(Body, 40, BodyP),
    format('~t~w~6|  ~w~w~n', [N, BodyP, JS]),
    (   memberchk(Role, [hyp, hyp_last])
    ->  D1 is D - 1, length(B1, D1), maplist(=('│ '), B1), atomic_list_concat(B1, Bars1),
        atom_length(IS, W0), W is max(8, min(W0 + 2, 30)),
        length(Ds, W), maplist(=('─'), Ds), atomic_list_concat(Ds, Dash),
        format('        ~w├~w~n', [Bars1, Dash])
    ;   true
    ).

% =========================================================================
% 8b. THE COUNTERMODEL TREE ITSELF (for display)
% =========================================================================
% nkt_tree(+Prems, +Concl, +Frame, +MaxW, -Tree)
% Builds the labeled tree with the same rules as the countermodel search,
% but keeps every branch of the branching rules (T→, F∧, connectedness).
% For an existential formula (true P/F, false H/G) the first witness
% choice is shown that leaves an open branch (or the first one if all
% close), so the open branch shown is the one the countermodel comes from.
%
% Tree = t(Lines, Tail)
%   Lines = [ln(Item, Just)]       Item = tt(L,F) | ff(L,F) | r(A,B) | eq(Y,X)
%   Tail  = open | cut | closed(Just) | split([Tree, ...])
%   Just  = j(Rule, ReferencedItems)

nkt_tree(Prems, Concl, Spec, MaxW, t(Init, Tail)) :-
    frame_conds(Spec, Cs), frame_modes(Cs, Modes),
    findall(L, (member(X, [Concl|Prems]), item_label(X, L)), Ls0), sort(Ls0, Labels),
    length(Labels, N0),
    findall(ln(I, j(premiss, [])),
            ( member(P, Prems), ( P = lf(L, F) -> I = tt(L, F) ; P = rel(A, B), I = r(A, B) ) ),
            Init0),
    Concl = lf(CL, CF),
    append(Init0, [ln(ff(CL, CF), j(conclusion, []))], Init),
    findall(tt(L, F), member(lf(L, F), Prems), T0),
    foldl([I, S0, S1]>>tr_add(I, S0, [], S1, _), [ff(CL, CF)|T0], [], Sig0),
    findall(A-B, member(rel(A, B), Prems), R0), sort(R0, Rel0),
    Max is max(MaxW, N0),
    tr_modes(Modes, Cs, N0, Max, ts(Sig0, Rel0, Labels, []), Tail).

% as the countermodel search: the next mode if no open branch and the bound
% was reached
tr_modes([Mode|Ms], Cs, N0, Max, S, Tail) :-
    tr_iterate(N0, Max, fm(Cs, Mode), S, Tail0, Cut),
    (   Ms \== [], Cut == true, \+ tr_has_open(t([], Tail0))
    ->  tr_modes(Ms, Cs, N0, Max, S, Tail)
    ;   Tail = Tail0
    ).

tr_iterate(K, Max, Frame, S, Tail, Cut) :-
    nb_setval(nkt_tcut, false),
    tr_build(Frame, K, S, t(Ls, T0)),
    Tree = t(Ls, T0),
    nb_getval(nkt_tcut, Cut0),
    (   ( tr_has_open(Tree) ; Cut0 == false ; K >= Max )
    ->  Tail = split1(Tree), Cut = Cut0
    ;   K1 is K + 1, tr_iterate(K1, Max, Frame, S, Tail, Cut)
    ).

tr_has_open(t(_, open)) :- !.
tr_has_open(t(_, split(Ts))) :- member(T, Ts), tr_has_open(T), !.
tr_has_open(t(_, split1(T))) :- tr_has_open(T).

% one step: closure, deterministic rule, branching rule, witness, or open
tr_build(Frame, _, ts(Sig, Rel, _, _), t([], closed(J))) :-
    tr_closed(Frame, Sig, Rel, J), !.
tr_build(Frame, K, ts(Sig, Rel, Ls, Eqs), t([ln(I, J)|Lines], Tail)) :-
    tr_det(Frame, Sig, Rel, I, J), !,
    tr_add(I, Sig, Rel, Sig1, Rel1),
    tr_build(Frame, K, ts(Sig1, Rel1, Ls, Eqs), t(Lines, Tail)).
tr_build(Frame, K, ts(Sig, Rel, Ls, Eqs), t([], split([T1, T2, T3]))) :-
    fhas(Frame, conn),
    member(X, Ls), member(Y, Ls), X @< Y,
    \+ memberchk(X-Y, Rel), \+ memberchk(Y-X, Rel), !,
    J = j(conn, []),
    tr_branch(Frame, K, ts(Sig, Rel, Ls, Eqs), r(X, Y), J, T1),
    tr_branch(Frame, K, ts(Sig, Rel, Ls, Eqs), r(Y, X), J, T2),
    cm_merge(Y, X, st(Sig, Rel, Ls, Eqs), st(Sig3, Rel3, Ls3, Eqs3)),
    tr_build(Frame, K, ts(Sig3, Rel3, Ls3, Eqs3), t(L3, Tl3)),
    T3 = t([ln(eq(Y, X), J)|L3], Tl3).
tr_build(Frame, K, S, t([], split([T1, T2]))) :-
    S = ts(Sig, _, _, _),
    (   member(tt(L, imp(A, B)), Sig),
        \+ memberchk(ff(L, A), Sig), \+ memberchk(tt(L, B), Sig)
    ->  J = j('→', [tt(L, imp(A, B))]), I1 = ff(L, A), I2 = tt(L, B)
    ;   member(ff(L, and(A, B)), Sig),
        \+ memberchk(ff(L, A), Sig), \+ memberchk(ff(L, B), Sig)
    ->  J = j('¬∧', [ff(L, and(A, B))]), I1 = ff(L, A), I2 = ff(L, B)
    ;   member(tt(L, or(A, B)), Sig),
        \+ memberchk(tt(L, A), Sig), \+ memberchk(tt(L, B), Sig)
    ->  J = j('∨', [tt(L, or(A, B))]), I1 = tt(L, A), I2 = tt(L, B)
    ), !,
    tr_branch(Frame, K, S, I1, J, T1),
    tr_branch(Frame, K, S, I2, J, T2).
tr_build(Frame, K, ts(Sig, Rel, Ls, Eqs), Tree) :-
    member(S, Sig), wit(S, Dir, L, Y, SY),
    \+ ( member(Y, Ls), related(Dir, Y, L, Rel), memberchk(SY, Sig) ), !,
    wit_rule(S, RN),
    findall(Opt, tr_wit_option(Frame, K, Dir, L, S, RN, Y-SY, ts(Sig, Rel, Ls, Eqs), Opt), Opts),
    (   Opts == []
    ->  Tree = t([], cut)
    ;   tr_pick(Frame, K, Opts, Tree)
    ).
tr_build(Frame, K, ts(Sig, Rel, Ls, Eqs), Tree) :-
    frame_need(Frame, Rel, Ls, Need), !,
    findall(Opt, tr_need_option(Need, K, ts(Sig, Rel, Ls, Eqs), Opt), Opts),
    (   Opts == []
    ->  Tree = t([], cut)
    ;   tr_pick(Frame, K, Opts, Tree)
    ).
tr_build(_, _, _, t([], open)).

% a frame condition met by a new point or by an existing one
tr_need_option(Need, K, ts(Sig, Rel, Ls, Eqs), opt(Lines, ts(Sig, Rel1, Ls1, Eqs))) :-
    need_option(Need, K, Ls, Eqs, nkt_tcut, opt(New, Edges, RN, Refs, Note)),
    ord_union(Ls, New, Ls1),
    exclude({Rel}/[E]>>memberchk(E, Rel), Edges, Edges1),
    Edges1 \== [],
    foldl([E, R0, R1]>>ord_add_element(R0, E, R1), Edges1, Rel, Rel1),
    findall(ln(r(A, B), j(RN, Refs, Note)), member(A-B, Edges1), Lines).

tr_branch(Frame, K, ts(Sig, Rel, Ls, Eqs), I, J, t([ln(I, J)|Lines], Tail)) :-
    tr_add(I, Sig, Rel, Sig1, Rel1),
    tr_build(Frame, K, ts(Sig1, Rel1, Ls, Eqs), t(Lines, Tail)).

tr_add(r(A, B), Sig, Rel, Sig, Rel1) :- !, ord_add_element(Rel, A-B, Rel1).
% unsigned trees (Jeffrey, Copeland): the line b : ¬A says that A is false at
% b, so tt(b, ¬A) brings ff(b, A) with it, without a line of its own
tr_add(tt(L, imp(A, bot)), Sig, Rel, Sig1, Rel) :- !,
    ord_add_element(Sig, tt(L, imp(A, bot)), Sig0), ord_add_element(Sig0, ff(L, A), Sig1).
tr_add(I, Sig, Rel, Sig1, Rel) :- ord_add_element(Sig, I, Sig1).

% witness options, in the order of the countermodel search
tr_wit_option(_, K, Dir, L, S, RN, C-SY, ts(Sig, Rel, Ls, Eqs), opt(Lines, ts(Sig1, Rel1, Ls1, Eqs))) :-
    length(Ls, N),
    (   N < K -> true ; nb_setval(nkt_tcut, true), fail ),
    findall(Z, member(Z=_, Eqs), Zs), append(Ls, Zs, Used),
    fresh_label(Used, C),
    edge(Dir, C, L, E), E = A-B,
    ord_add_element(Rel, E, Rel1), tr_add(SY, Sig, [], Sig1, _), ord_add_element(Ls, C, Ls1),
    format(atom(Note), 'new point ~w', [C]),
    Lines = [ln(r(A, B), j(RN, [S], Note)), ln(SY, j(RN, [S, r(A, B)]))].
tr_wit_option(_, _, Dir, L, S, RN, Y-SY, ts(Sig, Rel, Ls, Eqs), opt([ln(SY, j(RN, [S, r(A, B)]))], ts(Sig1, Rel, Ls, Eqs))) :-
    member(Y, Ls), related(Dir, Y, L, Rel), edge(Dir, Y, L, A-B),
    \+ memberchk(SY, Sig),
    tr_add(SY, Sig, [], Sig1, _).
tr_wit_option(Frame, _, Dir, L, S, RN, Y-SY, ts(Sig, Rel, Ls, Eqs), opt(Lines, ts(Sig1, Rel1, Ls, Eqs))) :-
    \+ strict_linear(Frame),
    member(Y, Ls), \+ related(Dir, Y, L, Rel), edge(Dir, Y, L, E), E = A-B,
    ord_add_element(Rel, E, Rel1), tr_add(SY, Sig, [], Sig1, _),
    format(atom(Note), 'existing point ~w', [Y]),
    (   memberchk(SY, Sig)
    ->  Lines = [ln(r(A, B), j(RN, [S], Note))]
    ;   Lines = [ln(r(A, B), j(RN, [S], Note)), ln(SY, j(RN, [S, r(A, B)]))]
    ).

tr_pick(Frame, K, Opts, Tree) :-
    findall(T, ( member(opt(Ls0, St), Opts),
                 tr_build(Frame, K, St, t(Ls1, Tl)),
                 append(Ls0, Ls1, Ls), T = t(Ls, Tl) ), Ts),
    (   member(T, Ts), tr_has_open(T) -> Tree = T ; Ts = [Tree|_] ).

wit_rule(tt(_, p(_)), 'P').
wit_rule(tt(_, f(_)), 'F').
wit_rule(ff(_, h(_)), '¬H').
wit_rule(ff(_, g(_)), '¬G').

tr_closed(_, Sig, _, j('×', [tt(L, bot)])) :- memberchk(tt(L, bot), Sig), !.
tr_closed(_, Sig, _, j('×', [tt(L, F), ff(L, F)])) :-
    member(ff(L, F), Sig), memberchk(tt(L, F), Sig), !.
tr_closed(Frame, _, Rel, j(irreflexivity, [r(A, A)])) :-
    strict_linear(Frame), member(A-A, Rel), !.

% deterministic rules, one new line at a time
tr_det(Frame, _, Rel, r(A, C), j(trans, [r(A, B), r(B, C)])) :-
    fhas(Frame, trans),
    member(A-B, Rel), member(B-C, Rel), \+ memberchk(A-C, Rel), !.
tr_det(Frame, Sig, Rel, r(X, X), j(refl, [])) :-
    fhas(Frame, refl),
    (   member(S, Sig), arg(1, S, X) ; member(X-_, Rel) ; member(_-X, Rel) ),
    \+ memberchk(X-X, Rel), !.
tr_det(Frame, _, Rel, r(B, A), j(sym, [r(A, B)])) :-
    fhas(Frame, sym),
    member(A-B, Rel), \+ memberchk(B-A, Rel), !.
tr_det(Frame, _, Rel, r(B, C), j(eucl, [r(A, B), r(A, C)])) :-
    fhas(Frame, eucl),
    member(A-B, Rel), member(A-C, Rel), \+ memberchk(B-C, Rel), !.
tr_det(_, Sig, Rel, I, J) :-
    member(S, Sig), tr_det1(S, Rel, I, J),
    \+ ( I = r(_, _) ), \+ memberchk(I, Sig), !.

% (¬¬) and (¬→); b : ¬⊥ is not written
tr_det1(ff(L, imp(A, B)), _, tt(L, A), j(R, [ff(L, imp(A, B))])) :-
    ( B == bot -> R = '¬¬' ; R = '¬→' ).
tr_det1(ff(L, imp(_, B)), _, ff(L, B), j('¬→', [ff(L, imp(_, B))])) :- B \== bot.
tr_det1(tt(L, and(A, _)), _, tt(L, A), j('∧', [tt(L, and(A, _))])).
tr_det1(tt(L, and(_, B)), _, tt(L, B), j('∧', [tt(L, and(_, B))])).
tr_det1(ff(L, or(A, _)), _, ff(L, A), j('¬∨', [ff(L, or(A, _))])).
tr_det1(ff(L, or(_, B)), _, ff(L, B), j('¬∨', [ff(L, or(_, B))])).
tr_det1(ff(L, p(A)), Rel, ff(Y, A), j('¬P', [ff(L, p(A)), r(Y, L)])) :- member(Y-L, Rel).
tr_det1(ff(L, f(A)), Rel, ff(Y, A), j('¬F', [ff(L, f(A)), r(L, Y)])) :- member(L-Y, Rel).
tr_det1(tt(L, h(A)), Rel, tt(Y, A), j('H', [tt(L, h(A)), r(Y, L)])) :- member(Y-L, Rel).
tr_det1(tt(L, g(A)), Rel, tt(Y, A), j('G', [tt(L, g(A)), r(L, Y)])) :- member(L-Y, Rel).

% ---- rendering ------------------------------------------------------------
% Lines are numbered in pre-order; references are resolved along the path.

% nkt_tree_text(+Tree): Unicode; nkt_tree_ascii(+Tree): plain ASCII
nkt_tree_ascii(Tree) :-
    setup_call_cleanup(nb_setval(nkt_tmode, ascii), nkt_tree_text_(Tree),
                       nb_setval(nkt_tmode, text)).
nkt_tree_text(Tree) :-
    nb_setval(nkt_tmode, text), nkt_tree_text_(Tree).

tmode(M) :- ( nb_current(nkt_tmode, M0), M0 == ascii -> M = ascii ; M = text ).

tsym(text, open, '○  open branch: countermodel').
tsym(text, cut, '…  size bound reached').
tsym(text, closed, '×  closed').
tsym(text, last, '└─ ').
tsym(text, mid, '├─ ').
tsym(text, bar, '│  ').
tsym(ascii, open, 'o  open branch: countermodel').
tsym(ascii, cut, '...  size bound reached').
tsym(ascii, closed, 'x  closed').
tsym(ascii, last, '`-- ').
tsym(ascii, mid, '|-- ').
tsym(ascii, bar, '|   ').

nkt_tree_text_(Tree) :-
    flag(nkt_tline, _, 1),
    tree_lines(Tree, '', '', [], Out),
    forall(member(L, Out), (write('    '), write(L), nl)).

tree_lines(t(Ls, Tail), P1, P, Map0, Out) :-
    lines_out(Ls, P1, P, Map0, Map, O1, First),
    ( First == true -> PT1 = P1 ; PT1 = P ),
    tail_out(Tail, PT1, P, Map, O2),
    append(O1, O2, Out).

lines_out([], _, _, M, M, [], true).
lines_out([ln(I, J)|Ls], P1, P, M0, M, [S|Ss], false) :-
    flag(nkt_tline, N, N + 1),
    item_text(I, IT), just_text(J, M0, JT),
    format(atom(Body), '~w~t~4|~w', [N, IT]),
    atom_concat(P1, Body, S0), pad_right(S0, 46, S1),
    atom_concat(S1, JT, S),
    map_add(I, N, M0, M1),
    lines_out(Ls, P, P, M1, M, Ss, _).

map_add(tt(L, imp(A, bot)), N, M, [tt(L, imp(A, bot))-N, ff(L, A)-N|M]) :- !.
map_add(eq(Y, X), N, M0, [eq(Y, X)-N|M]) :- !,
    findall(I1-K, ( member(I-K, M0), subst_item(Y, X, I, I1) ), M1),
    append(M1, M0, M).
map_add(I, N, M, [I-N|M]).

subst_item(Y, X, tt(L, F), tt(L1, F)) :- subst_l(Y, X, L, L1).
subst_item(Y, X, ff(L, F), ff(L1, F)) :- subst_l(Y, X, L, L1).
subst_item(Y, X, r(A, B), r(A1, B1)) :- subst_l(Y, X, A, A1), subst_l(Y, X, B, B1).

tail_out(open, P1, _, _, [S]) :- tmode(Md), tsym(Md, open, T), atom_concat(P1, T, S).
tail_out(cut, P1, _, _, [S]) :- tmode(Md), tsym(Md, cut, T), atom_concat(P1, T, S).
tail_out(closed(J), P1, _, M, [S]) :-
    J = j(R, Is),
    findall(N, ( member(I, Is), map_lookup(I, M, N) ), Ns),
    atomic_list_concat(Ns, ', ', NS),
    tmode(Md), tsym(Md, closed, CT),
    (   R == '×' -> format(atom(S), '~w~w: ~w', [P1, CT, NS])
    ;   format(atom(S), '~w~w: ~w (~w)', [P1, CT, NS, R])
    ).
tail_out(split1(T), P1, P, M, Out) :- tree_lines(T, P1, P, M, Out).
tail_out(split(Ts), P1, P, M, Out) :-
    tail_split(Ts, P1, P, M, true, Out).

tail_split([T], P1, P, M, First, Out) :- !,
    ( First == true -> Q1 = P1 ; Q1 = P ),
    tmode(Md), tsym(Md, last, Last),
    atom_length(Last, LL), length(Sp, LL), maplist(=(' '), Sp), atomic_list_concat(Sp, Blank),
    atom_concat(Q1, Last, A1), atom_concat(P, Blank, A),
    tree_lines(T, A1, A, M, Out).
tail_split([T|Ts], P1, P, M, First, Out) :-
    ( First == true -> Q1 = P1 ; Q1 = P ),
    tmode(Md), tsym(Md, mid, Mid), tsym(Md, bar, Bar),
    atom_concat(Q1, Mid, A1), atom_concat(P, Bar, A),
    tree_lines(T, A1, A, M, O1),
    tail_split(Ts, P1, P, M, false, O2),
    append(O1, O2, Out).

item_text(tt(L, F), S) :- tmode(M), fmt_item(M, lf(L, F), S).
item_text(ff(L, F), S) :- tmode(M), fmt_item(M, lf(L, imp(F, bot)), S).
item_text(r(A, B), S) :- tmode(M), fmt_item(M, rel(A, B), S).
item_text(eq(Y, X), S) :- format(atom(S), '~w = ~w', [Y, X]).

just_text(j(premiss, []), _, premiss) :- !.
just_text(j(conclusion, []), _, 'denied conclusion') :- !.
just_text(J, M, T) :- just_refs(J, M, T).

just_refs(j(R, Is, Note0), M, T) :- !,
    modal_note(Note0, Note),
    just_refs(j(R, Is), M, T0), format(atom(T), '~w (~w)', [T0, Note]).
just_refs(j(R00, Is), M, T) :-
    tmode(Md), modal_tree_rule(Md, R00, R0),
    ( Md == ascii -> asciify(R0, R) ; R = R0 ),
    findall(N, ( member(I, Is), map_lookup(I, M, N) ), Ns),
    (   Ns == [] -> T = R
    ;   atomic_list_concat(Ns, ', ', NS), format(atom(T), '~w ~w', [R, NS])
    ).

asciify(A, B) :-
    atom_chars(A, Cs),
    foldl([C, A0, A1]>>( C == '→' -> atom_concat(A0, '=>', A1)
                       ; C == '∧' -> atom_concat(A0, '&', A1)
                       ; C == '¬' -> atom_concat(A0, '~', A1)
                       ; atom_concat(A0, C, A1) ), Cs, '', B).

map_lookup(I, M, N) :- copy_term(I, I1), member(I0-N, M), I0 = I1, !.


% ---- LaTeX (qtree)
% The tree is given as LaTeX source for the qtree package (\usepackage{qtree}),
% between the comment lines "% qtree: begin" and "% qtree: end", in a center
% environment (so that Org's LaTeX preview recognizes it as is). It is not
% rendered by MathJax (which has no qtree): only the source is printed.
% Each node of the qtree is a maximal non-branching segment of the tree,
% typeset as a tabular (line number, signed formula, justification).

nkt_tree_latex(Tree, S) :-
    flag(nkt_tline, _, 1),
    tl_node(Tree, [], 1, A),
    format(string(S), '% qtree: begin (\\usepackage{qtree})~n\\begin{center}~n\\Tree ~w~n\\end{center}~n% qtree: end~n', [A]).

% tl_node(+Tree, +Map, +Depth, -Atom)
tl_node(T, M0, D, A) :-
    tl_rows(T, M0, Rows, Tail, M),
    atomic_list_concat(Rows, '', RowsA),
    tl_indent(D, Ind),
    sub_atom(Ind, 1, _, 0, Pad),
    format(atom(Label), '{\\begin{tabular}[t]{rll}~n~w~w\\end{tabular}}', [RowsA, Pad]),
    (   Tail = split(Ts)
    ->  D1 is D + 1, tl_indent(D1, Ind1),
        maplist({M,D1}/[Ti, Ai]>>tl_node(Ti, M, D1, Ai), Ts, As),
        atomic_list_concat(As, Ind1, Kids0),
        format(atom(Kids), '~w~w', [Ind1, Kids0]),
        format(atom(A), '[.~w~w~w]', [Label, Kids, Ind])
    ;   D =:= 1
    ->  format(atom(A), '[.~w ]', [Label])
    ;   A = Label
    ).

tl_indent(D, Ind) :-
    N is 2*D, length(L, N), maplist(=(' '), L), atomic_list_concat(['\n'|L], Ind).

tl_rows(t(Ls, Tail), M0, Rows, TailOut, M) :-
    tl_lines(Ls, M0, M1, R1),
    (   Tail = split1(T)
    ->  tl_rows(T, M1, R2, TailOut, M)
    ;   Tail = closed(j(_, Is))
    ->  findall(N, ( member(I, Is), map_lookup(I, M1, N) ), Ns),
        atomic_list_concat(Ns, ',', NS),
        format(atom(R), ' & $\\times$ & closed: ~w \\\\~n', [NS]),
        R2 = [R], TailOut = closed, M = M1
    ;   Tail == open
    ->  R2 = [' & $\\circ$ & open: countermodel \\\\\n'], TailOut = open, M = M1
    ;   Tail == cut
    ->  R2 = [' & $\\ldots$ & size bound reached \\\\\n'], TailOut = cut, M = M1
    ;   R2 = [], TailOut = Tail, M = M1
    ),
    append(R1, R2, Rows).

tl_lines([], M, M, []).
tl_lines([ln(I, J)|Ls], M0, M, [R|Rs]) :-
    flag(nkt_tline, N, N + 1),
    tl_item(I, IS),
    tl_just(J, M0, JS),
    format(atom(R), '~w & $~w$ & $~w$ \\\\~n', [N, IS, JS]),
    map_add(I, N, M0, M1),
    tl_lines(Ls, M1, M, Rs).

tl_item(tt(L, F), S) :- fmt_item(latex, lf(L, F), S).
tl_item(ff(L, F), S) :- fmt_item(latex, lf(L, imp(F, bot)), S).
tl_item(r(A, B), S) :- fmt_item(latex, rel(A, B), S).
tl_item(eq(Y, X), S) :- format(atom(S), '~w = ~w', [Y, X]).

tl_just(j(premiss, []), _, '\\mbox{premiss}') :- !.
tl_just(j(conclusion, []), _, '\\mbox{denied conclusion}') :- !.
tl_just(j(R, Is, Note0), M, S) :- !,
    modal_note(Note0, Note),
    tl_just(j(R, Is), M, S0), format(atom(S), '~w\\ \\mbox{(~w)}', [S0, Note]).
tl_just(j(R, Is), M, S) :-
    tl_rule(R, RS),
    findall(N, ( member(I, Is), map_lookup(I, M, N) ), Ns),
    (   Ns == [] -> S = RS
    ;   atomic_list_concat(Ns, ',', NS), format(atom(S), '~w\\ ~w', [RS, NS])
    ).

tl_rule(R, S) :- modal, modal_tree_rule(latex, R, S), S \== R, !.
tl_rule(refl, '\\mathrm{refl}') :- !.
tl_rule(sym, '\\mathrm{sym}') :- !.
tl_rule(eucl, '\\mathrm{eucl}') :- !.
tl_rule(trans, '\\mathrm{trans}') :- !.
tl_rule(conn, '\\mathrm{conn}') :- !.
tl_rule(irreflexivity, '\\mbox{irreflexivity}') :- !.
tl_rule('ser_R', '\\mathrm{ser}_R') :- !.
tl_rule('ser_L', '\\mathrm{ser}_L') :- !.
tl_rule('dens<', '\\mathrm{dens}_<') :- !.
tl_rule(R, S) :-
    atom_chars(R, Cs),
    foldl([C, A0, A1]>>( C == '→' -> atom_concat(A0, '{\\to}', A1)
                       ; C == '∧' -> atom_concat(A0, '{\\land}', A1)
                       ; C == '¬' -> atom_concat(A0, '{\\neg}', A1)
                       ; memberchk(C, ['P', 'F', 'G', 'H']) -> format(atom(A1), '~w\\mathbf{~w}', [A0, C])
                       ; atom_concat(A0, C, A1) ), Cs, '', S).

% the rules of the tree in the modal language: (◇), (¬□), (□), (¬◇), (ser)
modal_tree_rule(M, R, S) :-
    modal, modal_tree_name(R, Neg, O), !,
    (   M == latex
    ->  tense_op(latex, O, OD), ( Neg == true -> atom_concat('{\\neg}', OD, S) ; S = OD )
    ;   tense_op(M, O, OD), ( Neg == true -> atom_concat('¬', OD, S) ; S = OD )
    ).
modal_tree_rule(M, 'ser_R', S) :- modal, !, ( M == latex -> S = '\\mathrm{ser}' ; S = ser ).
modal_tree_rule(_, R, R).

modal_tree_name('F', false, 'F').
modal_tree_name('G', false, 'G').
modal_tree_name('¬F', true, 'F').
modal_tree_name('¬G', true, 'G').

modal_note(N0, N) :-
    (   modal, atom(N0), sub_atom(N0, B, _, A, point)
    ->  sub_atom(N0, 0, B, _, Pre), sub_atom(N0, _, A, 0, Post),
        atomic_list_concat([Pre, world, Post], N)
    ;   N = N0 ).

% =========================================================================
% 9. TOP LEVEL
% =========================================================================

nkt(S) :- nkt(S, []).

:- initialization(set_stream(user_output, encoding(utf8))).
nkt(S, Opts) :- nkt(S, Opts, _), !.

% nkt(+Sequent, +Opts, -Result)
%   Result = result(Countermodel, Proof)
%   output(latex) (default): as G4+ -- plain ASCII text, and the proofs
%   as raw LaTeX under the section headers, which SWI-Tinker draws below
%   them; output(text): Unicode trees and Fitch proofs in the terminal.
nkt(S, Opts0, R) :-
    normalize_opts(Opts0, _, _),
    nkt_parse_dirs(S, Prems, Cs),
    (   Cs = [Concl]
    ->  nkt_run(S, Prems, Concl, Opts0, R)
    ;   Cs = [C1, C2],
        format('~n=== ~w~n    biconditional: each direction is proved separately, as in G4+~n', [S]),
        dir_title(Prems, C1, T1), dir_title(Prems, C2, T2),
        (   is_list(Opts0) -> O0 = Opts0 ; O0 = [Opts0] ),
        normalize_opts(O0, Opts, _),
        (   option(output(text), Opts)
        ->  nkt_run(T1, Prems, C1, O0, R1),
            nkt_run(T2, Prems, C2, O0, R2)
        ;   % LaTeX: as G4+, the output is grouped by style, not by direction,
            % so that SWI-Tinker renders the two directions in each section
            nkt_run(T1, Prems, C1, [defer_nd(true)|O0], R1),
            nkt_run(T2, Prems, C2, [defer_nd(true)|O0], R2),
            print_latex_dirs([1-T1-R1, 2-T2-R2], Prems, Opts)
        ),
        R = iff(R1, R2)
    ).

print_latex_dirs(Ds, Prems, Opts) :-
    include([_-_-result(_, P)]>>( P = rule(_, _, _, _) ; P = lemma(_, _, _) ), Ds, Ok),
    (   Ok == [] -> true
    ;   format('--- Natural Deduction (tree style) ---~n~n'),
        forall(member(I-T-result(_, P), Ok),
               ( format('Direction ~w: ~w~n~n', [I, T]),
                 forall(sub_lemma(P, Nm, C, PL),
                        ( lemma_ascii(Nm, NA), fmt_item(ascii, C, CS),
                          format('Lemma ~w : ~w~n~n', [NA, CS]), nkt_latex(PL), nl )),
                 nkt_latex(P), nl )),
        (   option(fitch(false), Opts) -> true
        ;   format('--- Natural Deduction (flag style) ---~n~n'),
            forall(member(I-T-result(_, P), Ok),
                   ( format('Direction ~w: ~w~n~n', [I, T]),
                     with_fitch_style(Opts, nkt_fitch_latex(Prems, P)), nl ))
        ),
        format('Q.E.D.~n')
    ).

dir_title(Prems, C, T) :-
    maplist([P, X]>>fmt_item(text, P, X), Prems, Ps),
    fmt_item(text, C, CS),
    (   Ps == [] -> T = CS
    ;   atomic_list_concat(Ps, ', ', PS), format(atom(T), '~w ⊢ ~w', [PS, CS])
    ).

nkt_run(S, Prems, Concl, Opts0, result(CM, Proof)) :-
    normalize_opts(Opts0, Opts, Frame),
    option(output(Out), Opts, latex),
    option(max_worlds(MaxW), Opts, 7),
    (   memberchk(tl, Opts) -> ( Out == text -> TLs = ' + ∧I_TL' ; TLs = ' + &I_TL' ) ; TLs = '' ),
    format('~n=== ~w~n', [S]),
    frame_name(Frame, FN), format('    system: ~w~w~n', [FN, TLs]),
    nkt_countermodel(Prems, Concl, Frame, MaxW, CM),
    (   option(tree(false), Opts) -> true
    ;   nkt_tree(Prems, Concl, Frame, MaxW, Tree),
        format('    Countermodel tree:~n'),
        ( Out == text -> nkt_tree_text(Tree) ; nkt_tree_ascii(Tree) ), nl
    ),
    report_cm(CM, Frame, Out),
    (   ( Out == text ; option(tree(false), Opts) ) -> true
    ;   nkt_tree(Prems, Concl, Frame, MaxW, TreeL), nkt_tree_latex(TreeL, TL),
        format('~n--- Countermodel tree (LaTeX, qtree) ---~n~n~w~n', [TL])
    ),
    (   CM = countermodel(_), \+ memberchk(tl, Opts)
    ->  frame_name(Frame, FN2),
        format('    => not derivable in ~w (soundness).~n', [FN2]),
        Proof = none
    ;   (   CM = countermodel(_)
        ->  ( Out == text -> TLn = '∧I_TL' ; TLn = '&I_TL' ),
            format('    ~w is enabled: searching for a derivation anyway.~n', [TLn])
        ;   true
        ),
        modal_sequent(Prems, Concl, Opts, Out),
        (   nkt_prove(Prems, Concl, Opts, P)
        ->  (   nkt_check(P, Prems, Opts)
            ->  format('    Proof found and checked.~n~n'),
                (   option(defer_nd(true), Opts) -> true      % printed by nkt/3
                ;   Out == text -> print_text_output(Prems, P, Opts)
                ;   print_latex_output(Prems, P, Opts)
                ),
                Proof = P
            ;   format('    Proof found but REJECTED by the checker.~n'),
                Proof = rejected(P)
            )
        ;   (   nkt_limit_reached
            ->  option(inferences(Lim), Opts, 30000000),
                format('    No proof found within the inference bound (~D).~n', [Lim])
            ;   format('    No proof found within the depth bound.~n')
            ),
            Proof = none
        )
    ).

% In the modal language, when the countermodel tree closes, the proof in
% G4m (g4m.pl: G4+ for modal logic, a labelled G4 sequent calculus) comes
% before the natural deduction of nkm, in the layout of G4+, with the
% weakest logic (minimal, intuitionistic, classical) in which the formula
% is valid. Option sequent(false) leaves it out. G4m is loaded beside nkt
% (prover_loader.pl in SWI-Tinker; ../g4m/g4m.pl otherwise).
modal_sequent(Prems, Concl, Opts, Out) :-
    (   modal, \+ option(sequent(false), Opts),
        current_predicate(g4m:(g4m_section/5))
    ->  findall(X, ( member(X, [refl, sym, trans, eucl, ser_r]), memberchk(X, Opts) ), Fr),
        g4m:g4m_from_nkt(Prems, Concl, Ps1, G1),
        (   Out == text -> M = text ; M = latex ),
        catch(g4m:g4m_section(Ps1, G1, Fr, M, _), E,
              ( print_message(warning, E), format('    G4m: no sequent proof (error).~n') )),
        nl
    ;   true
    ).

% as in G4+: section headers, then raw LaTeX
print_latex_output(Prems, P, Opts) :-
    format('--- Natural Deduction (tree style) ---~n~n'),
    forall(sub_lemma(P, Nm, C, PL),
           ( lemma_ascii(Nm, NA), fmt_item(ascii, C, CS),
             format('Lemma ~w : ~w~n~n', [NA, CS]),
             nkt_latex(PL), nl )),
    nkt_latex(P), nl,
    (   option(fitch(false), Opts) -> true
    ;   format('--- Natural Deduction (flag style) ---~n~n'),
        with_fitch_style(Opts, nkt_fitch_latex(Prems, P)), nl
    ),
    format('Q.E.D.~n').

lemma_ascii(Nm, A) :- sub_atom(Nm, 1, _, 0, L), format(atom(A), 'Delta_~w', [L]).

print_text_output(Prems, P, Opts) :-
    print_lemmas(P, Opts),
    nkt_text(P), nl,
    (   option(fitch(false), Opts) -> true
    ;   format('    Fitch style:~n~n'), with_fitch_style(Opts, nkt_fitch_text(Prems, P)), nl
    ),
    (   option(latex(false), Opts) -> true
    ;   nkt_latex(P), nl,
        (   option(fitch(false), Opts) -> true
        ;   with_fitch_style(Opts, nkt_fitch_latex(Prems, P)), nl
        )
    ).

% normalize_opts(+Opts0, -Opts, -Conds): system(kl) adds trans and conn,
% ser adds ser_r and ser_l; Conds are the frame conditions (section 4a)
normalize_opts(O00, O, Cs) :-
    (   is_list(O00) -> O0a = O00 ; O0a = [O00] ),        % nkt(S, kl) as nkt(S, [kl])
    foldl([X, A0, A]>>( system_name(X, Ys) -> append(A0, Ys, A) ; append(A0, [X], A) ), O0a, [], O0),
    check_opts(O0),
    (   memberchk(system(kl), O0) -> union(O0, [trans, conn], O1) ; O1 = O0 ),
    (   memberchk(ser, O1)
    ->  ( modal -> union(O1, [ser_r], O2) ; union(O1, [ser_r, ser_l], O2) )
    ;   O2 = O1 ),
    (   memberchk(conn, O2) -> union(O2, [trans], O) ; O = O2 ),
    findall(C, ( member(C, [trans, conn, ser_r, ser_l, dens, refl, sym, eucl]), memberchk(C, O) ), Cs0),
    frame_conds(Cs0, Cs).

% Names of systems, usable as options: nkt(S, kl), nkt(S, [linq, tl]).
% system(Name) is also accepted. Kt is Lemmon's minimal tense logic (no
% condition on <), as in Copeland and Volpe; K4t adds transitivity; Kl is
% Volpe's linear tense logic (Lin in Venema's chapter "Temporal Logic");
% Lin.Q (Venema) adds no first and no last point and density: the logic of
% the rationals.
% Modal systems (nkm/2): K, D, T, B, K4, S4, S5, K5, KD45, KB, with the
% frame conditions that define them (ser for D: every world sees a world).
system_name(k, []) :- modal.
system_name(d, [ser_r]) :- modal.
system_name(t, [refl]) :- modal.
system_name(b, [refl, sym]) :- modal.
system_name(k4, [trans]) :- modal.
system_name(s4, [refl, trans]) :- modal.
system_name(s5, [refl, sym, trans]) :- modal.
system_name(k5, [eucl]) :- modal.
system_name(kd45, [ser_r, trans, eucl]) :- modal.
system_name(kb, [sym]) :- modal.
system_name(kt, []).
system_name(k4t, [trans]).
system_name(kl, [system(kl)]).
system_name(linq, [system(kl), ser, dens]).
system_name(system(N), Os) :- N \== kl, system_name(N, Os).

standard_name(Cs, N) :- modal, !, modal_name(Cs, N).
standard_name([], 'Kt').
standard_name([trans], 'K4t').
standard_name([conn, trans], 'Kl').
standard_name([conn, dens, ser_l, ser_r, trans], 'Lin.Q, the logic of the rationals').

% unknown options are reported, with the list of the known ones
check_opts(Os) :-
    (   member(O, Os), \+ known_opt(O)
    ->  format(user_error, '~nnkt: unknown option ~q.~n', [O]),
        nkt_help_short(user_error), fail
    ;   true
    ).

known_opt(O) :- atom(O), memberchk(O, [trans, conn, ser, ser_r, ser_l, dens, tl]), !.
known_opt(O) :- modal, atom(O), memberchk(O, [refl, sym, eucl]), !.
known_opt(system(kl)) :- !.
known_opt(O) :- compound(O), functor(O, F, 1),
    memberchk(F, [lemma, max_depth, max_worlds, inferences, geo_max, latex, output,
                  tree, fitch, trans_place, sequent, defer_nd]).

% nkm/1,2,3: the modal language. □A is G A and ◇A is F A of the temporal
% core; a formula without a label is at the world w, and a formula alone
% is a theorem to prove: nkm("□(p → q) → (□p → □q)"), nkm("□p ⊢ ◇p", d).
nkm(S) :- nkm(S, k).
nkm(S, Opts) :- nkm(S, Opts, _), !.
nkm(S, Opts, R) :- with_lang(modal, nkt(S, Opts, R)).

% -------------------------------------------------------------------------
% nkt_weakest(+Sequent), nkm_weakest(+Sequent): prove/1 of the SWI-Tinker
% demos (examples/nkt.pl, examples/nkm.pl).  As G4+ finds the weakest of
% minimal, intuitionistic and classical logic, these find the systems in
% which the sequent is valid, from the weakest: Kt, K4t, Kl, Lin.Q (tense
% logic), K, D, T, B, K4, S4, S5 (modal logic).  The verdict in each system
% is the one of the countermodel tree (a countermodel, or the tree closes,
% or undetermined within the size bound).  Then the countermodels of the
% strongest systems in which the sequent is not valid, and the proof in the
% weakest system in which it is (the first one in the list, if there are
% two that are not comparable, such as B and S4).
% Code: Claude (Anthropic), for Joseph Vidal-Rosset.
% -------------------------------------------------------------------------
nkt_weakest(S) :- with_lang(temporal, weakest(S)).

% nkt_tinker_prove(+Query): prove/1 of the SWI-Tinker demo (examples/nkt.pl),
% for both languages.  prove("...") finds the weakest system, modal if the
% text has a modal operator (□ ◇ [] <>) or the relation R, tense otherwise;
% prove(System:"...") is nkm("...", System) if System names a modal system
% or condition (k, d, t, b, k4, s4, s5, k5, kd45, kb, refl, sym, eucl),
% nkt("...", System) otherwise.
nkt_tinker_prove(Sys:S) :- !,
    (   modal_system_spec(Sys) -> nkm(S, Sys) ; nkt(S, Sys) ),
    teachers_note.
nkt_tinker_prove(S) :-
    (   modal_text(S) -> nkm_weakest(S) ; nkt_weakest(S) ).

modal_system_spec(Sys) :-
    (   is_list(Sys) -> member(X, Sys) ; X = Sys ),
    atom(X), memberchk(X, [k, d, t, b, k4, s4, s5, k5, kd45, kb, refl, sym, eucl]), !.

modal_text(S) :-
    atom_string(A, S),
    (   member(M, ['□', '◇', '[]', '<>']), sub_atom(A, _, _, _, M)
    ->  true
    ;   % the relation R between two labels (w R v), not an atom R (Q & R)
        atom_codes(A, Cs), append(_, [C0, 0' , 0'R, 0' , C2|_], Cs),
        code_type(C0, alnum), code_type(C2, alnum)
    ), !.
nkm_weakest(S) :- with_lang(modal, weakest(S)).

weakest_systems(Ss) :- ( modal -> Ss = [k, d, t, b, k4, s4, s5] ; Ss = [kt, k4t, kl, linq] ).

% stronger(S1, S2): S2 proves at least what S1 proves (fewer frames)
stronger(S, S).
stronger(S1, S2) :- strictly_stronger(S1, S2).
strictly_stronger(S1, S2) :- weaker_than(S1, S2).
strictly_stronger(S1, S3) :- weaker_than(S1, S2), strictly_stronger(S2, S3).
weaker_than(k, d).  weaker_than(d, t).  weaker_than(t, b).  weaker_than(t, s4).
weaker_than(k, k4). weaker_than(k4, s4). weaker_than(b, s5). weaker_than(s4, s5).
weaker_than(kt, k4t). weaker_than(k4t, kl). weaker_than(kl, linq).

system_label(S, L) :-
    (   modal -> ( modal_system_label(S, L) -> true ; upcase_atom(S, L) )
    ;   memberchk(S-L, [kt-'Kt', k4t-'K4t', kl-'Kl', linq-'Lin.Q']) ).
modal_system_label(k4, 'K4'). modal_system_label(s4, 'S4'). modal_system_label(s5, 'S5').

weakest(S) :-
    nkt_parse_dirs(S, Prems, Cs),
    weakest_systems(Ss),
    findall(Sys-V, ( member(Sys, Ss), system_verdict(Prems, Cs, Sys, V) ), SVs),
    ( modal -> Lang = 'modal' ; Lang = 'tense' ),
    findall(Sys, member(Sys-closed, SVs), Valid),
    findall(Sys, member(Sys-countermodel, SVs), Invalid),
    include(minimal_in(Valid), Valid, MinValid),
    include(maximal_in(Invalid), Invalid, MaxInvalid),
    % first the countermodels and the proof, then the summary (as in G4+)
    format('~n=== ~w~n', [S]),
    format('    Search for the weakest ~w system in which it is valid.~n', [Lang]),
    (   MaxInvalid == [] -> true
    ;   maplist(system_label, MaxInvalid, MIL), atomic_list_concat(MIL, ' and ', MIS),
        format('    Countermodels in ~w, the strongest systems in which it is not valid~n    (they are countermodels in the weaker systems too):~n', [MIS]),
        forall(member(Sys, MaxInvalid), run_system(S, Sys, [tree(false)]))
    ),
    (   MinValid = [Best|_]
    ->  system_label(Best, BL), format('~n    The proof in ~w:~n', [BL]),
        run_system(S, Best, [])
    ;   true ),
    format('~n=== Summary: ~w~n', [S]),
    format('    Validity in the ~w systems, from the weakest:~n', [Lang]),
    forall(member(Sys-V, SVs),
           ( system_label(Sys, L), verdict_word(V, W), format('      ~w~t~13|~w~n', [L, W]) )),
    (   MinValid = [_|_]
    ->  maplist(system_label, MinValid, MVL), atomic_list_concat(MVL, ' and ', MVS),
        format('    Weakest system(s) in which it is valid: ~w.~n', [MVS])
    ;   findall(Sys, member(Sys-unknown, SVs), Unk),
        (   Unk == []
        ->  format('    Valid in none of these systems.~n')
        ;   maplist(system_label, Unk, UL), atomic_list_concat(UL, ' and ', US),
            format('    Shown valid in none of these systems (undetermined in ~w).~n', [US]) )
    ),
    teachers_note,
    !.

% teachers_note: the last line of the output in SWI-Tinker (WebAssembly,
% flag emscripten), not in a terminal
teachers_note :-
    (   current_prolog_flag(emscripten, true)
    ->  format("~nTeachers: for the key that draws these proofs, please write to joseph@vidal-rosset.net~n", [])
    ;   true ).

run_system(S, Sys, Opts) :-
    (   modal -> nkm(S, [Sys|Opts]) ; nkt(S, [Sys|Opts]) ).

% the verdict of the countermodel tree in one system; a biconditional is
% valid if both directions are
system_verdict(Prems, Cs, Sys, V) :-
    normalize_opts([Sys], _, Frame),
    findall(V1, ( member(C, Cs), nkt_countermodel(Prems, C, Frame, 7, CM), cm_verdict(CM, V1) ), Vs),
    (   memberchk(countermodel, Vs) -> V = countermodel
    ;   memberchk(unknown, Vs) -> V = unknown
    ;   V = closed ).

cm_verdict(countermodel(_), countermodel) :- !.
cm_verdict(closed, closed) :- !.
cm_verdict(_, unknown).

verdict_word(closed, 'valid (the countermodel tree closes)').
verdict_word(countermodel, 'not valid (countermodel)').
verdict_word(unknown, 'undetermined (no countermodel within the size bound)').

minimal_in(Valid, S) :- \+ ( member(S2, Valid), S2 \== S, stronger(S2, S) ).
maximal_in(Invalid, S) :- \+ ( member(S2, Invalid), S2 \== S, stronger(S, S2) ).

nkm_page :-
    URL = 'https://g4-mic.vidal-rosset.net/wasm/composer/modal.html',
    format('Query builder: ~w~n', [URL]),
    atom_string(URL, S),
    G =.. [:=, _, open(S, "_blank")],
    catch(( call(G) -> true ; true ), _, true).

nkm_help :-
    nkt_version(V),
    format('~nnkm (nkt ~w) -- countermodels and proofs in labeled natural deduction~n', [V]),
    format('for modal logics (Simpson 1994, Viganò 2000), on the core of nkt~n~n'),
    format('Usage:  nkm("formula", System).     nkm("premisses |- conclusion", System).~n'),
    format('        nkm("[](p => q) => ([]p => []q)").       nkm("[]p => p", t).~n'),
    format('        nkm("w : []p, w R v |- v : p", k).~n~n'),
    format('Syntax: [] or □ (necessarily), <> or ◇ (possibly), ~~ & | => <=> # |-,~n'),
    format('        w : A (A at the world w; w by default), w R v (v is accessible from w)~n~n'),
    format('System  conditions on R~n'),
    format('k       none (default)                  t       reflexive~n'),
    format('d       serial                          b       reflexive, symmetric~n'),
    format('k4      transitive                      s4      reflexive, transitive~n'),
    format('k5      euclidean                       s5      reflexive, symmetric, transitive~n'),
    format('kb      symmetric                       kd45    serial, transitive, euclidean~n~n'),
    format('Conditions that can be combined: refl, sym, trans, eucl, ser~n'),
    format('When the countermodel tree closes, the proof in G4m (G4+ for modal logic) comes~n'),
    format('first, with the weakest logic (minimal, intuitionistic, classical); then the~n'),
    format('natural deduction of nkm. G4m alone: g4m("formula", System).~n~n'),
    format('Other: output(text), tree(false), sequent(false), fitch(false), fitch(labelled),~n       max_depth(N),'),
    format(' max_worlds(N)~n~n'),
    format('Fitch style (Fitch 1952, with worlds): □ in the margin marks a strict subproof,~n'),
    format('whose flag is its world. R□: □A outside, A inside; R4: □A reiterated as □A~n'),
    format('(trans); □E: □A gives A at the same world (refl). fitch(labelled): R as lines.~n~n'),
    format('Query builder (check boxes): nkm_page.~n').

nkt_help_short(S) :-
    format(S, 'Systems:    kt (default), k4t, kl, linq~n', []),
    format(S, 'SWI-Tinker demos: prove("...") finds the weakest system; prove(System:"...")~n', []),
    format(S, '            is nkt("...", System) (nkm in the modal demo)~n', []),
    format(S, 'Conditions: trans, ser (= ser_r, ser_l), ser_r, ser_l, dens~n', []),
    format(S, 'Other:      tl, lemma(S), output(text), tree(false), fitch(false),~n', []),
    format(S, '            max_depth(N), max_worlds(N), inferences(N), geo_max(N)~n', []),
    format(S, 'Help:       nkt_help.    Query builder (check boxes): nkt_page.~n', []).

% nkt_help: systems, conditions and examples
nkt_help :-
    nkt_version(V),
    format('~nnkt ~w -- countermodels and proofs in Volpe''s N(Kt), N(Kl) and extensions~n~n', [V]),
    format('Usage:  nkt("premisses |- conclusion", Options).~n'),
    format('        nkt("|- b : FQ => FFQ", [kl, dens]).~n'),
    format('        nkt("b : ~~(PQ & FQ), d < b, b < c |- b : ~~Q", kl).~n~n'),
    format('System   conditions on <                           name~n'),
    format('kt       none (default)                            Kt (Lemmon, Copeland, Volpe)~n'),
    format('k4t      transitive                                K4t~n'),
    format('kl       transitive, connected (linear)            Kl (Volpe) = Lin~n'),
    format('linq     linear, no first or last point, dense     Lin.Q, the logic of the rationals~n~n'),
    format('Conditions that can be added to any system:~n'),
    format('ser_r    no last point   (rule ser_R)    ser   both ser_r and ser_l~n'),
    format('ser_l    no first point  (rule ser_L)    dens  dense (rule dens<)~n~n'),
    nkt_help_short(user_output),
    format('Modal logic: nkm("[]p => p", t).  See nkm_help.~n').

% nkt_page: the query builder (a page with check boxes that writes the
% query and opens SWI-Tinker with it). In SWI-Tinker (WebAssembly) the page
% is opened in a new tab through JavaScript (library(wasm), :=/2); the URL
% is always printed as well, for pop-up blockers and for native SWI-Prolog.
nkt_page_url('https://g4-mic.vidal-rosset.net/wasm/nkt/composer.html').

nkt_page :-
    nkt_page_url(URL),
    format('Query builder: ~w~n', [URL]),
    atom_string(URL, S),
    G =.. [:=, _, open(S, "_blank")],
    catch(( call(G) -> true ; true ), _, true).

% the modal systems, from their frame conditions
modal_name([], 'K').
modal_name([ser_r], 'D').
modal_name([refl], 'T').
modal_name([refl, sym], 'B').
modal_name([trans], 'K4').
modal_name([refl, trans], 'S4').
modal_name([refl, sym, trans], 'S5').
modal_name([eucl], 'K5').
modal_name([eucl, ser_r, trans], 'KD45').
modal_name([sym], 'KB').

modal_cond_word(refl, reflexive).
modal_cond_word(sym, symmetric).
modal_cond_word(trans, transitive).
modal_cond_word(eucl, euclidean).
modal_cond_word(ser_r, serial).

modal_words(Cs, W) :-
    findall(X, ( member(C, Cs), modal_cond_word(C, X) ), Xs),
    (   Xs == [] -> W = '' ; atomic_list_concat(Xs, ', ', W0), atom_concat(W0, ' ', W) ).

geo_or_trans_name(trans, ' + trans').
geo_or_trans_name(ser_r, ' + ser').
geo_or_trans_name(refl, ' + refl').
geo_or_trans_name(sym, ' + sym').
geo_or_trans_name(eucl, ' + eucl').

% names and descriptions, built from the conditions
frame_name(Spec, Name) :- modal, !,
    frame_conds(Spec, Cs),
    findall(X, ( member(C, Cs), geo_or_trans_name(C, X) ), Xs),
    atomic_list_concat(['N(K)'|Xs], Name0),
    (   modal_name(Cs, MN), Cs \== [] -> format(atom(Name), '~w (~w)', [Name0, MN]) ; Name = Name0 ).

frame_name(Spec, Name) :-
    frame_conds(Spec, Cs),
    (   memberchk(conn, Cs) -> B = 'N(Kl)'
    ;   memberchk(trans, Cs) -> B = 'N(Kt) + trans<'
    ;   B = 'N(Kt)'
    ),
    findall(X, ( member(C-X, [ser_r-' + ser_R', ser_l-' + ser_L', dens-' + dens<']),
                 memberchk(C, Cs) ), Xs),
    (   standard_name(Cs, SN), \+ memberchk(SN, ['Kt', 'Kl']),
        Cs \== []
    ->  format(atom(Std), ' (~w)', [SN]), append(Xs, [Std], Xs1)
    ;   Xs1 = Xs
    ),
    atomic_list_concat([B|Xs1], Name).

frame_extras(Cs, Ex) :-
    findall(X, ( member(C-X, [ser_r-'no last point', ser_l-'no first point', dens-'dense']),
                 memberchk(C, Cs) ), Xs),
    (   Xs == [] -> Ex = '' ; atomic_list_concat(Xs, ', ', X0), format(atom(Ex), ' (~w)', [X0]) ).

frame_desc(Spec, _, D) :- modal, !,
    frame_conds(Spec, Cs), modal_words(Cs, W), atom_concat(W, frame, D).
frame_desc(Spec, model(_, R, _, _), D) :-
    frame_conds(Spec, Cs), frame_extras(Cs, Ex),
    (   memberchk(conn, Cs)
    ->  (   member(W-W, R)
        ->  B = 'finite linear order with clusters'
        ;   B = 'strict linear order'
        )
    ;   memberchk(trans, Cs) -> B = 'transitive frame'
    ;   B = 'Kt frame, no condition on <'
    ),
    atom_concat(B, Ex, D).

frame_class(Spec, D) :- modal, !,
    frame_conds(Spec, Cs), modal_words(Cs, W), atomic_list_concat(['every ', W, frame], D).
frame_class(Spec, D) :-
    frame_conds(Spec, Cs), frame_extras(Cs, Ex),
    (   memberchk(conn, Cs) -> B = 'every strict linear order'
    ;   memberchk(trans, Cs) -> B = 'every transitive frame'
    ;   B = 'every frame'
    ),
    atom_concat(B, Ex, D).

report_cm(CM, Frame) :- report_cm(CM, Frame, text).

report_cm(countermodel(M), Frame, Out) :- !,
    frame_desc(Frame, M, FD),
    format('    Countermodel (~w):~n', [FD]),
    print_model(M, Out),
    (   M = model(_, R, _, _), member(W-W, R), frame_conds(Frame, Cs), memberchk(conn, Cs)
    ->  format('      A point w with w < w stands for a cluster. Bulldozing (Segerberg,~n      Burgess) turns the model into a strict linear order with the same~n      conditions in which the same labeled formulas are true.~n')
    ;   true
    ).
report_cm(closed, Frame, _) :- !,
    frame_class(Frame, FC),
    format('    The countermodel tree closes: valid in ~w.~n', [FC]).
report_cm(unknown, _, _) :-
    format('    No countermodel within the size bound.~n').

print_model(M) :- print_model(M, text).

print_model(model(Ws, R, V, Lam), Out) :-
    ( Out == text -> Arrow = '↦' ; Arrow = '->' ),
    atomic_list_concat(Ws, ', ', WS),
    format('      W = {~w}~n', [WS]),
    rel_sym(text, RSym),
    findall(S, (member(A-B, R), format(atom(S), '~w ~w ~w', [A, RSym, B])), Rs),
    atomic_list_concat(Rs, ', ', RS),
    format('      ~w = {~w}~n', [RSym, RS]),
    forall(member(Q-Qs, V),
           ( atomic_list_concat(Qs, ', ', QS), format('      V(~w) = {~w}~n', [Q, QS]) )),
    findall(S, (member(L-W, Lam), L \== W, format(atom(S), '~w ~w ~w', [L, Arrow, W])), Ids),
    (   Ids == [] -> true
    ;   atomic_list_concat(Ids, ', ', IS), format('      labels identified: ~w~n', [IS])
    ).

print_lemmas(P, _) :-
    forall(sub_lemma(P, Nm, C, PL),
           ( fmt_item(text, C, CS),
             format('    Lemma ~w : ~w~n~n', [Nm, CS]),
             nkt_text(PL), nl )).

sub_lemma(lemma(Nm, C, P), Nm, C, P).
sub_lemma(rule(_, _, Ps, _), Nm, C, P) :- member(Q, Ps), sub_lemma(Q, Nm, C, P).

% =========================================================================
% 10. HTML EXPORT (MathJax 3 + bussproofs)
% =========================================================================
% nkt_html(+File, +Entries): Entries = [entry(Title, Sequent, Opts)]

nkt_html(File, Entries) :- nkt_html(File, Entries, []).

% nkt_html(+File, +Entries, +PageOpts)
%   Entries:  entry(Title, Sequent, Opts) or entry(Title, Sequent, Opts, NoteHtml)
%   PageOpts: title(T), h1(H), intro(Html), footer(Html), open(true),
%             sources(true)  (show the LaTeX sources),
%             tree_img(Src)  (countermodel tree as an image compiled with qtree)
nkt_html(File, Entries, PO) :-
    setup_call_cleanup(open(File, write, S, [encoding(utf8)]),
                       html_page(S, Entries, PO), close(S)).

html_escape(S0, S) :-
    format(atom(S1), '~w', [S0]),
    atomic_list_concat(P1, '&', S1), atomic_list_concat(P1, '&amp;', S2),
    atomic_list_concat(P2, '<', S2), atomic_list_concat(P2, '&lt;', S3),
    atomic_list_concat(P3, '>', S3), atomic_list_concat(P3, '&gt;', S).

html_css('body{font-family:Georgia,"Times New Roman",serif;max-width:960px;margin:2em auto;padding:0 16px;line-height:1.5;color:#1d1d1b;background:#fff}h1{font-size:1.6em;margin-bottom:.2em}h2{margin-top:2.2em;font-size:1.2em}a{color:#7a2b14}.seq{font-family:"DejaVu Sans Mono",Menlo,Consolas,monospace;font-size:.92em}.sys{color:#666}.note{font-style:italic;color:#444}a.tinker{font-style:normal;white-space:nowrap;margin-left:.4em}a.tinker::before{content:"▸ "}.proof{padding:.5em 0;max-width:100%}.proof mjx-container[display="true"]{overflow-x:auto;overflow-y:hidden;padding:.3em 0;margin:0!important}.proof mjx-container[display="true"]>mjx-math{margin:0 auto}.verdict{font-weight:bold}summary{cursor:pointer;color:#7a2b14;margin:.6em 0}.fitch{font-size:.95em;margin:.6em 0 1em;overflow-x:auto}.fl{display:flex;align-items:stretch;min-height:2.1em;position:relative}.fn{width:2.2em;text-align:right;padding-right:1em;align-self:center}.fb{display:inline-block;width:1em;border-left:1px solid #222}.ff{align-self:center;padding:.15em .8em .15em 0}.fhyp{border-bottom:1px solid #222;margin-left:-1em;padding-left:1em}.fw{border:1px solid #222;padding:0 .2em;font-size:.85em}.fmod{position:absolute;margin-left:-1.1em;align-self:center}.fj{position:absolute;left:var(--jcol);top:50%;transform:translateY(-50%);color:#333;white-space:nowrap}pre{background:#f6f6f2;padding:.6em;overflow-x:auto;line-height:1.3;font-family:"DejaVu Sans Mono",Menlo,Consolas,monospace;font-size:.88em}footer{margin-top:3em;border-top:1px solid #ddd;padding-top:.8em;font-size:.9em;color:#555}ul.toc li{margin:.3em 0}.tree{overflow-x:auto;margin:.6em 0}.tree img{display:block;margin:0 auto;max-width:none}').

html_head(S, Title) :-
    format(S, '<!doctype html>~n<html lang="en"><head><meta charset="utf-8">~n', []),
    format(S, '<meta name="viewport" content="width=device-width, initial-scale=1">~n', []),
    format(S, '<title>~w</title>~n', [Title]),
    format(S, '<script>window.MathJax={loader:{load:["[tex]/bussproofs"]},tex:{packages:{"[+]":["bussproofs"]},inlineMath:[["$","$"]]}};</script>~n', []),
    format(S, '<script src="https://cdn.jsdelivr.net/npm/mathjax@3.2.2/es5/tex-chtml.js"></script>~n', []),
    html_css(CSS),
    format(S, '<style>~w</style>~n</head><body>~n', [CSS]).

html_page(S, Entries, PO) :-
    option(title(T), PO, 'N(Kt) proofs'),
    option(h1(H1), PO, 'Proofs in N(K<sub>t</sub>) / N(K<sub>l</sub>)'),
    html_head(S, T),
    format(S, '<h1>~w</h1>~n', [H1]),
    (   option(intro(I), PO) -> format(S, '~w~n', [I]) ; true ),
    forall(member(E, Entries), html_entry(S, E, PO)),
    (   option(footer(F), PO) -> format(S, '<footer>~w</footer>~n', [F]) ; true ),
    format(S, '</body></html>~n', []).

html_entry(S, entry(Title, Seq, Opts), PO) :- !,
    html_entry(S, entry(Title, Seq, Opts, ''), PO).
html_entry(S, entry(Title, Seq, Opts0, Note), PO) :-
    normalize_opts(Opts0, Opts, Frame),
    nkt_parse(Seq, Prems, Concl),
    option(max_worlds(MaxW), Opts, 7),
    (   memberchk(tl, Opts) -> TL = ' + ∧I<sub>TL</sub>' ; TL = '' ),
    frame_name(Frame, FN0), html_escape(FN0, FN),
    html_escape(Seq, SeqE),
    (   option(open(true), PO) -> Open = ' open' ; Open = '' ),
    format(S, '<h2>~w</h2>~n<p><span class="seq">~w</span> &nbsp; <span class="sys">[~w~w]</span></p>~n',
           [Title, SeqE, FN, TL]),
    (   Note \== '' -> format(S, '<p class="note">~w</p>~n', [Note]) ; true ),
    nkt_countermodel(Prems, Concl, Frame, MaxW, CM),
    with_output_to(string(CMS), report_cm(CM, Frame)), html_escape(CMS, CMSE),
    nkt_tree(Prems, Concl, Frame, MaxW, Tree),
    (   option(tree_img(Img), PO)
    ->  % the tree as compiled by LaTeX with qtree (an image), and its source
        nkt_tree_latex(Tree, QT), html_escape(QT, QTE),
        file_name_extension(ImgBase, _, Img), file_name_extension(ImgBase, pdf, Pdf),
        format(S, '<details~w><summary>Countermodel tree</summary><div class="tree"><img src="~w" alt="countermodel tree (qtree)"></div><p class="sys">Typeset with qtree (<a href="~w">PDF</a>).</p><details><summary>LaTeX source (qtree)</summary><pre>~w</pre></details></details>~n', [Open, Img, Pdf, QTE])
    ;   with_output_to(string(TS), nkt_tree_text(Tree)), html_escape(TS, TSE),
        format(S, '<details~w><summary>Countermodel tree</summary><pre>~w</pre></details>~n', [Open, TSE])
    ),
    format(S, '<pre>~w</pre>~n', [CMSE]),
    (   ( CM \= countermodel(_) ; memberchk(tl, Opts) ),
        nkt_prove(Prems, Concl, Opts, P),
        nkt_check(P, Prems, Opts)
    ->  (   CM = countermodel(_)
        ->  format(S, '<p class="verdict">Derivable with ∧I<sub>TL</sub>, although the countermodel above shows that the premisses do not entail the conclusion: ∧I<sub>TL</sub> does not preserve truth.</p>~n', [])
        ;   format(S, '<p class="verdict">Derivation found and checked:</p>~n', [])
        ),
        forall(sub_lemma(P, Nm, C, PL),
               ( fmt_item(latex, C, CL), lemma_tex(Nm, NT),
                 format(S, '<p>$~w$ : derivation of $~w$</p>~n', [NT, CL]),
                 nkt_latex_string(PL, LS),
                 format(S, '<div class="proof">~n~w</div>~n', [LS]) )),
        nkt_latex_string(P, PS),
        format(S, '<div class="proof">~n~w</div>~n', [PS]),
        nkt_fitch_html_string(Prems, P, FS),
        format(S, '<details~w><summary>Fitch style</summary>~n~w</details>~n', [Open, FS]),
        (   option(sources(true), PO)
        ->  findall(L, ( sub_lemma(P, _, _, PL2), nkt_latex_string(PL2, L) ), Ls),
            atomic_list_concat(Ls, '\n', LemTex),
            nkt_fitch_latex_string(Prems, P, FT),
            atomic_list_concat([LemTex, PS, '\n% fitch.sty (J. W. Klüwer)\n', FT], Src),
            html_escape(Src, SrcE),
            format(S, '<details><summary>LaTeX sources (bussproofs, fitch)</summary><pre>~w</pre></details>~n', [SrcE])
        ;   true
        )
    ;   CM = countermodel(_)
    ->  format(S, '<p class="verdict">Not derivable: by soundness, the countermodel shows that no derivation exists in ~w.</p>~n', [FN])
    ;   format(S, '<p class="verdict">No derivation found within the bounds.</p>~n', [])
    ).

% -------------------------------------------------------------------------
% SWI-Tinker demo (examples/nkt.pl = nkt/nkt.pl + these lines, written by
% nkt/tinker/deploy-composer.sh): tense logic (Volpe's N(Kt), N(Kl) and
% their extensions) and modal logic (nkm, with the sequent proofs of G4m,
% g4m/g4m.pl, loaded at start by prover_loader.pl).
%   prove("Sequent")         the weakest system in which the sequent is
%                            valid: K, D, T, B, K4, S4, S5 if the text has a
%                            modal operator (□ ◇ [] <>) or the relation R,
%                            Kt, K4t, Kl, Lin.Q otherwise; the countermodels
%                            in the others, the proof in the weakest
%   prove(System:"Sequent")  as nkm("Sequent", System) for a modal system
%                            (k, d, t, b, k4, s4, s5, k5, kd45, kb), as
%                            nkt("Sequent", System) otherwise (kt, k4t, kl,
%                            linq); System may be a list: [kl, dens]
% SWI-Tinker draws the proofs.  The query builders write
% ensure_loaded('examples/nkt.pl'), prove(...): the toplevel checks every
% predicate of a query before running it, and prove/1 is already there
% (G4+), whereas nkt/2 and nkm/2 come with the demo.  prove/1 redefines
% prove/1 of G4+, and SWI-Prolog says so ("Redefined static procedure
% prove/1"): reload the page to get G4+ back.
% -------------------------------------------------------------------------
user:prove(Q) :- nkt:nkt_tinker_prove(Q).
