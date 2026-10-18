:- encoding(utf8).
:- consult(compare).
:- abolish(case/2).
case("□□□(p → q) → (□□□p → □□□q)", k).
case("□p ∨ □q → □(□p ∨ □q)", s4).
case("□(p → q) ∧ □(q → r) → □(p → r)", k).
case("◇◇◇p → ◇p", s4).
case("□p → □□□□p", s4).
case("□(□p → q) ∨ □(□q → p)", s4).
case("□(□p → q) ∨ □(□q → p)", s5).
case("◇□◇p → ◇p", s5).
case("◇p ∧ ◇q → ◇(p ∧ q)", s5).
case("□(◇p → □◇p)", s5).
case("◇□(p ∨ q) → □◇p ∨ ◇q", s5).
case("¬□⊥", d).
case("□(p → □p) → (◇p → □p)", s5).
case("(□(p → q) ∧ ◇(p ∧ r)) → ◇(q ∧ r)", k).
case("□□p → □p", t).
case("◇□p → □◇p", s4).
