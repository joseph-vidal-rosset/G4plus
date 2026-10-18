:- encoding(utf8).
% Operators declared globally by G4+ and nanoCoP (i_operators.pl,
% nanocop_tptp2.pl). nkt must load and run correctly after them.
:- op( 500, fy,  ~).
:- op(1000, xfy, &).
:- op(1100, xfy, '|').
:- op(1110, xfy, =>).
:- op(1130, xfy, <=>).
:- op( 500, xfy, :).
:- op( 500, fy,  !).
:- op( 500, fy,  ?).
:- op( 500, fy,  all).
:- op( 500, fy,  ex).
:- op(1130, xfy, <~>).
:- op(1110, xfy, <=).
:- op(1100, xfy, '~|').
:- op(1000, xfy, ~&).
:- op( 400, xfx, =).
:- op( 300, xf,  !).
:- op( 299, fx,  $).
:- op( 500, xfy, ' ').

host_check :-
    use_module('../nkt'),
    with_output_to(string(O1), nkt("x : ¬P(Q ∧ FQ) ⊢ x : ¬(PQ ∧ FQ)", [trans])),
    sub_string(O1, _, _, _, "Proof found and checked"),
    with_output_to(string(O2), nkt("b : ¬(PQ ∧ FQ), d < b, b < c ⊢ b : ¬Q", [system(kl)])),
    sub_string(O2, _, _, _, "not derivable"),
    with_output_to(string(O3), nkt("b : ¬(PQ ∧ FQ), d < b, b < c ⊢ b : ¬Q", [tl])),
    sub_string(O3, _, _, _, "\\begin{fitch}"),
    with_output_to(string(O4), nkm("□p ∧ ◇(q ∨ r) → ◇(p ∧ q) ∨ ◇(p ∧ r)", [k, tree(false)])),
    sub_string(O4, _, _, _, "--- Sequent Calculus Proof ---"),
    sub_string(O4, _, _, _, "--- Minimal logic ---"),
    sub_string(O4, _, _, _, "Proof found and checked"),
    writeln('% host operators (G4+, nanoCoP): nkt and G4m load and run correctly').
