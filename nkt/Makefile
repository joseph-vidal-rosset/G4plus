# nkt -- N(Kt)/N(Kl) prover
#   make test     run all tests
#   make golden   regenerate the bussproofs reference files (then: git diff)
#   make demo     rebuild demo/appendix-demo.html

SWIPL ?= swipl
TESTS  = tests/test_appendix.pl tests/test_logic.pl \
         tests/test_checker.pl tests/test_golden.pl

.PHONY: test golden demo

test:
	$(SWIPL) -g "run_tests, halt" -t "halt(1)" $(TESTS)

golden:
	$(SWIPL) -g "write_golden, halt" -t "halt(1)" tests/test_golden.pl

demo:
	cd demo && $(SWIPL) -g "demo, halt" -t "halt(1)" demo.pl
