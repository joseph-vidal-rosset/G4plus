% b2b_demo.pl -- the examples of the L3 course, in one LaTeX document
:- use_module(bethtobell).
course([((p => q) | (q => p)),
         (~p => ~(p & ~q) | ~q),
         (p => (q => p)),
         (((~ ~p => p) => (~p | p)) => (~ ~p | ~p)),
         ((p => q) => (~q => ~p)),
         ((~q => ~p) => (p => q)),
         ((~p | q) => (p => q)),
         ((p => q) => (~p | q)),
         (~ ~p => p),
         (~(p & q) => (~p | ~q)),
         (~p | p),
         (~ ~(~p | p)),
         (p => (q | r)),
         (?[x]: ~f(x) => ~ ![x]:f(x)),
         (~ ![x]:f(x) => ?[x]: ~f(x)),
         (![x]:f(x) => ~ ?[x]: ~f(x)),
         (~ ?[x]: ~f(x) => ![x]:f(x)),
         (![x]:(p | q(x)) => (p | ![x]:q(x))),
         (?[y]:(d(y) => ![x]:d(x)))]).
go :- course(L), b2b_all(L, 'b2b_examples.tex').
