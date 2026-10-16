:- encoding(utf8).
% Example pages for make site. Pages of one's own go in
% ../private/site-pages.pl (not under version control), which is read
% instead of this file when it exists.

site_h1('nkt — derivations and countermodels').
site_index_title('nkt — derivations and countermodels').
site_intro('Derivations and countermodels produced and checked by the prover (<a href="~w">more</a>). Each page gives the countermodel tree (typeset with qtree), the verdict, the derivation as a tree and in Fitch style, and its LaTeX source.').

% page(Slug, Section, Title, Sequent, Options, Note)
page('dens', '1', 'Density: FA → FFA',
     "⊢ b : FQ → FFQ", [kl, dens],
     'Volpe\'s derivation of the axiom DENS<sub>R</sub>, with the rule dens&lt;.').
page('dens-refuted', '2', 'FA → FFA is not valid in K<sub>l</sub>',
     "⊢ b : FQ → FFQ", [kl],
     'A strict linear order with two points refutes it.').
page('ser', '3', 'No last instant: F⊤',
     "⊢ b : F(A ∨ ¬A)", [kl, ser_r],
     'The axiom SER<sub>R</sub>, with the rule ser<sub>R</sub>.').
page('clusters', '4', 'Unbounded time is not dense',
     "⊢ x : FQ → FFQ", [kl, ser],
     'A finite linear order with a cluster at each end: the integers after bulldozing.').
