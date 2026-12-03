.PHONY: paper lean check

paper:
	latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=build paper/main.tex

lean:
	lake build

check:
	bash verification/two_scale/check.sh
