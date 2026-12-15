
% -------------------------------------------------------------------------
% SWI-Tinker demo (examples/nkt.pl = nkt/nkt.pl + these lines, written by
% nkt/tinker/deploy-composer.sh).  prove("Sequent") finds the tense systems
% Kt, K4t, Kl, Lin.Q in which the sequent is valid, from the weakest, gives
% the countermodels of the others and the proof in the weakest; Ctrl-M
% draws the proofs.  prove(System:"Sequent") chooses a system (System as
% in nkt/2: kt, k4t, kl, linq, or a list such as [kl, dens]).  The query
% ensure_loaded(...), prove(...) passes the check of the toplevel, which looks
% for every predicate of a query before running it: prove/1 is already
% there (G4+), nkt/2 is not, until the demo is loaded.
% prove/1 redefines prove/1 of G4+, loaded at start, and SWI-Prolog says
% so ("Redefined static procedure prove/1"): reload the page to get G4+
% back.  The modal demo (examples/nkm.pl) defines the same module: load
% one of them per page.  The query builders use ensure_loaded/1: loading
% nkt.pl again in a session where it has already proved something makes
% the next proof loop (a known problem of reloading nkt).
% -------------------------------------------------------------------------
user:prove(Sys:S) :- !, nkt:nkt(S, Sys).
user:prove(S) :- nkt:nkt_weakest(S).

