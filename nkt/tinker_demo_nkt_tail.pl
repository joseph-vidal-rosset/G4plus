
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
