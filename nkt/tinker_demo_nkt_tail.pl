
% -------------------------------------------------------------------------
% SWI-Tinker demo (examples/nkt.pl = nkt/nkt.pl + these lines, written by
% nkt/tinker/deploy-composer.sh).  prove("Sequent") finds the tense systems
% Kt, K4t, Kl, Lin.Q in which the sequent is valid, from the weakest, gives
% the countermodels of the others and the proof in the weakest; Ctrl-M
% draws the proofs.  nkt("Sequent", Options) chooses a system.
% prove/1 redefines prove/1 of G4+, loaded at start, and SWI-Prolog says
% so ("Redefined static procedure prove/1"): reload the page to get G4+
% back.  The modal demo (examples/nkm.pl) defines the same module: load
% one of them per page.
% -------------------------------------------------------------------------
user:prove(S) :- nkt:nkt_weakest(S).

% The other commands of the module, in user too: in SWI-Tinker a query
% consult('examples/...') may import them into another module than user.
:- module_property(nkt, exports(Es)),
   forall(member(P, Es), catch(user:import(nkt:P), _, true)).
