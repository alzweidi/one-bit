CXX := clang++
CXXFLAGS := -std=c++17 -O3 -Wall -Wextra -Wpedantic -mcpu=native
CC := clang
PATCHES := 4 4x5 5 5x6 6 7 8 9 10 11 12 14 16
.PHONY: all test study demo verify
all: build/solve build/returns build/triple build/control build/family build/extension build/large_targets build/budgets build/check_budgets
build:
	mkdir -p build
build/returns: src/returns.cpp | build
	$(CXX) $(CXXFLAGS) $< -o $@
build/triple: archive/pilot/triple.c | build
	$(CC) -O3 -fblocks -mcpu=native -DLEN=352 -DAGE=33 $< -o $@
build/extension: archive/pilot/triple.c | build
	$(CC) -O3 -fblocks -mcpu=native -DVECTOR -DLEN=480 -DAGE=33 $< -o $@
test: all
	python3 -m unittest discover -s tests -v
build/full-91001.bin: build/large_targets
	$< 91001 6144 --full-index > $@.tmp && mv $@.tmp $@
demo: build/solve build/control build/full-91001.bin
	python3 demo/server.py
study: build/returns build/control build/family build/solve build/large_targets build/budgets build/check_budgets
	python3 scripts/study.py
	python3 scripts/coverage_scan.py
	python3 scripts/large_targets.py
	python3 scripts/budget_scan.py
	python3 scripts/independent_check.py $(PATCHES) > results/atlas.csv
verify: test
	python3 scripts/independent_check.py
	python3 scripts/scale_certificate.py
	python3 scripts/independent_check.py $(PATCHES) > build/atlas.csv
	cmp results/atlas.csv build/atlas.csv
	python3 scripts/study.py --check
	python3 scripts/coverage_scan.py --check
	python3 scripts/large_targets.py --check
	python3 scripts/budget_scan.py --check
build/control: src/control.cpp | build
	$(CXX) $(CXXFLAGS) $< -o $@
build/family: src/family.c | build
	$(CC) -std=c11 -O3 -Wall -Wextra $< -o $@
build/solve: src/solve.c src/evolve.S | build
	$(CC) -O3 -mcpu=native -Wall -Wextra $^ -o $@
build/large_targets: src/large_targets.cpp src/evolve.S | build
	$(CXX) $(CXXFLAGS) $^ -o $@
build/budgets: src/budgets.cpp | build
	$(CXX) $(CXXFLAGS) $< -o $@
build/check_budgets: src/check_budgets.cpp | build
	$(CXX) $(CXXFLAGS) $< -o $@

.PHONY: audit stretch
build/audit_rectangles: src/audit_rectangles.cpp | build
	$(CXX) $(CXXFLAGS) $< -o $@
build/audit_coefficients: src/audit_coefficients.cpp | build
	$(CXX) $(CXXFLAGS) $< -o $@
build/audit_sizes: src/audit_sizes.cpp | build
	$(CXX) $(CXXFLAGS) $< -o $@
.PHONY: sizes
sizes: build/audit_sizes
	python3 scripts/odd_catalogue.py
	python3 scripts/check_nondyadic.py
	build/audit_sizes
audit: sizes build/audit_rectangles build/audit_coefficients build/full-91001.bin
	build/audit_coefficients
	build/audit_rectangles
	python3 scripts/large_targets.py --pilot --index build/full-91001.bin
stretch: | build
	python3 scripts/independent_check.py 32 > build/stretch-32.csv
	cmp results/stretch-32.csv build/stretch-32.csv

# a project-local toolchain takes precedence when present. on a fresh
# checkout, elan reads the pinned toolchain from formal/lean-toolchain.
LEAN_PATH_PREFIX := $(if $(wildcard build/lean/bin/lean),$(CURDIR)/build/lean/bin:,)
.PHONY: proofs paper
proofs: | build
	@export PATH="$(LEAN_PATH_PREFIX)$$PATH"; cd formal && \
	 lean --version && lake build && lake env lean Audit.lean > ../build/axioms.txt && \
	 python3 ../scripts/check_proofs.py ../build/axioms.txt --mutate && \
	 diff -u axioms.txt ../build/axioms.txt && lake env leanchecker -v OneBit && \
	 echo "lean rechecked the proof modules. the axiom report matches formal/axioms.txt."
paper:
	python3 scripts/figures.py --check
	# keep the pdf creation time stable across builds of the same manuscript.
	@epoch=$${SOURCE_DATE_EPOCH:-$$(git log -1 --format=%ct -- paper/one-bit.tex paper/patterns.tex 2>/dev/null)}; \
	 if test -n "$$epoch"; then export SOURCE_DATE_EPOCH="$$epoch"; fi; \
	 cd paper && tectonic --keep-logs one-bit.tex
