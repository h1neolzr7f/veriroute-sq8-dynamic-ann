.PHONY: verify lean figures pdf review clean

verify:
	python3 scripts/independent_verify.py

lean:
	lean lean/VeriRouteSQ8Invariant.lean

figures:
	uv run --with matplotlib --with numpy python3 scripts/make_figures.py

pdf:
	tectonic --keep-logs paper/main.tex

review:
	python3 scripts/review_harness.py

clean:
	rm -f paper/*.aux paper/*.bbl paper/*.blg paper/*.log paper/*.out paper/*.pdf
