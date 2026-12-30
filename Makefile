.PHONY: paper proof verify
paper:
	cd paper && latexmk -pdf -halt-on-error -interaction=nonstopmode main.tex
	cp paper/main.pdf relaxed-collatz.pdf
proof:
	cd lean && lake build
verify: proof
	cd lean && ./scripts/verify_coverage.sh && ./scripts/verify_direct.sh && ./scripts/verify_general.sh
