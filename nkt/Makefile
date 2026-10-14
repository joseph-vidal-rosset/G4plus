# nkt -- N(Kt)/N(Kl) prover
#   make test     run all tests
#   make golden   regenerate the bussproofs reference files (then: git diff)
#   make demo     rebuild demo/appendix-demo.html
#   make site     static pages for the blog in site/out/

SWIPL ?= swipl
TESTS  = tests/test_appendix.pl tests/test_logic.pl tests/test_linear.pl tests/test_fitch.pl \
         tests/test_checker.pl tests/test_golden.pl

.PHONY: test golden demo site

test:
	$(SWIPL) -g "run_tests, halt" -t "halt(1)" $(TESTS)
	cd tests && $(SWIPL) -g "host_check, halt" -t "halt(1)" host_ops.pl

golden:
	$(SWIPL) -g "write_golden, halt" -t "halt(1)" tests/test_golden.pl

demo:
	cd demo && $(SWIPL) -g "demo, halt" -t "halt(1)" demo.pl

# static pages for the blog (relative links: copy site/out/ anywhere)
ARTICLE_URL ?= https://vidal-rosset.net/
TINKER_URL  ?= https://g4-mic.vidal-rosset.net/wasm/tinker
SITE_OUT    ?= out

site:
	cd site && $(SWIPL) -g "make_site('$(SITE_OUT)', '$(ARTICLE_URL)', '$(TINKER_URL)'), halt" -t "halt(1)" site.pl
