
% -------------------------------------------------------------------------
% SWI-Tinker demo (examples/nkm.pl = nkt/nkt.pl + these lines, written by
% nkt/tinker/deploy-composer.sh): modal logic, on the core of nkt, with the
% sequent proofs of G4m (g4m/g4m.pl, loaded at start by prover_loader.pl).
% prove("Sequent") finds the modal systems K, D, T, B, K4, S4, S5 in which
% the sequent is valid, from the weakest, gives the countermodels of the
% others and the proofs in the weakest; Ctrl-M draws the proofs.
% nkm("Sequent", Options) chooses a system.
% prove/1 redefines prove/1 of G4+, loaded at start, and SWI-Prolog says
% so ("Redefined static procedure prove/1"): reload the page to get G4+
% back.  The tense demo (examples/nkt.pl) defines the same module: load
% one of them per page.
% -------------------------------------------------------------------------
user:prove(S) :- nkt:nkm_weakest(S).

% The other commands of the module, in user too: in SWI-Tinker a query
% consult('examples/...') may import them into another module than user.
:- module_property(nkt, exports(Es)),
   forall(member(P, Es), catch(user:import(nkt:P), _, true)).
