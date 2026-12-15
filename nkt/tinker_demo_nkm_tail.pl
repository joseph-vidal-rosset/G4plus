
% -------------------------------------------------------------------------
% SWI-Tinker demo (examples/nkm.pl = nkt/nkt.pl + these lines, written by
% nkt/tinker/deploy-composer.sh): modal logic, on the core of nkt, with the
% sequent proofs of G4m (g4m/g4m.pl, loaded at start by prover_loader.pl).
% prove("Sequent") finds the modal systems K, D, T, B, K4, S4, S5 in which
% the sequent is valid, from the weakest, gives the countermodels of the
% others and the proofs in the weakest; Ctrl-M draws the proofs.
% prove(System:"Formula") chooses a system (System as in nkm/2: k, d, t,
% b, k4, s4, s5, k5, kd45, or a list such as [s4, output(text)]).  The
% query ensure_loaded(...), prove(...) passes the check of the toplevel, which
% looks for every predicate of a query before running it: prove/1 is
% already there (G4+), nkm/2 is not, until the demo is loaded.
% prove/1 redefines prove/1 of G4+, loaded at start, and SWI-Prolog says
% so ("Redefined static procedure prove/1"): reload the page to get G4+
% back.  The tense demo (examples/nkt.pl) defines the same module: load
% one of them per page.  The query builders use ensure_loaded/1: loading
% nkt.pl again in a session where it has already proved something makes
% the next proof loop (a known problem of reloading nkt).
% -------------------------------------------------------------------------
user:prove(Sys:S) :- !, nkt:nkm(S, Sys).
user:prove(S) :- nkt:nkm_weakest(S).

