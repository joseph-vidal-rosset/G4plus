
% -------------------------------------------------------------------------
% SWI-Tinker demo (examples/bethtobell.pl = b2b/bethtobell.pl + these lines,
% written by nkt/tinker/deploy-composer.sh).
% prove(Formula) gives both trees, the intuitionistic (Bell) tree first,
% then the classical (Beth) tree: their LaTeX source, which SWI-Tinker
% draws, then the verdicts.  It redefines prove/1 of G4+, loaded at start,
% and SWI-Prolog says so ("Redefined static procedure prove/1"): reload
% the page to get G4+ back.
% -------------------------------------------------------------------------
user:prove(F) :- bethtobell:b2b_prove(F).

