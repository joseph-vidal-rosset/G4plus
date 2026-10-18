# nkt -- N(Kt)/N(Kl) prover
#   make test     run all tests
#   make golden   regenerate the bussproofs reference files (then: git diff)
#   make site     static pages for the blog in site/out/

SWIPL ?= swipl
TESTS  = tests/test_cases.pl tests/test_volpe.pl tests/test_modal.pl tests/test_logic.pl tests/test_linear.pl tests/test_fitch.pl \
         tests/test_checker.pl tests/test_golden.pl \
         tests/test_extensions.pl tests/test_g4m.pl

.PHONY: test golden demo site

test:
	$(SWIPL) -g "run_tests, halt" -t "halt(1)" $(TESTS)
	cd tests && $(SWIPL) -g "host_check, halt" -t "halt(1)" host_ops.pl

golden:
	$(SWIPL) -g "write_golden, halt" -t "halt(1)" tests/test_golden.pl

demo:
	cd private/demo && $(SWIPL) -g "demo, halt" -t "halt(1)" demo.pl

# static pages for the blog (relative links: copy site/out/ anywhere)
ARTICLE_URL ?= https://vidal-rosset.net/
TINKER_URL  ?= https://g4-mic.vidal-rosset.net/wasm/tinker
SITE_OUT    ?= out

# the countermodel trees are typeset with LaTeX (qtree) and converted to SVG:
# needs pdflatex (with the standalone and qtree packages) and pdftocairo
site:
	cd site && $(SWIPL) -g "make_site('$(SITE_OUT)', '$(ARTICLE_URL)', '$(TINKER_URL)'), halt" -t "halt(1)" site.pl
	cd site/$(SITE_OUT)/trees && for f in *.tex; do \
	  pdflatex -interaction=nonstopmode -halt-on-error $$f > /dev/null || { echo "LaTeX error in $$f"; exit 1; }; \
	  pdftocairo -svg $${f%.tex}.pdf $${f%.tex}.svg; \
	done && rm -f *.aux *.log && echo "trees compiled (qtree -> svg)"
