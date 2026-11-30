TITLE = "AlgebraicGamesProofs: Formal Verification of Compositional Game Theory"
AUTHOR = "AlgebraicGames.jl"

# Lean source files in document order
LEAN_FILES = \
	AlgebraicGamesProofs/LensCategory.lean \
	AlgebraicGamesProofs/MonoidalLens.lean \
	AlgebraicGamesProofs/NashEquilibrium.lean \
	AlgebraicGamesProofs/WelfareOrdering.lean \
	AlgebraicGamesProofs/SIRDynamics.lean \
	AlgebraicGamesProofs/ForwardBackward.lean \
	AlgebraicGamesProofs/DiscreteTimeOpenGames.lean \
	AlgebraicGamesProofs/OpenGameCospan.lean \
	AlgebraicGamesProofs/Stratification.lean \
	AlgebraicGamesProofs/Coend.lean \
	AlgebraicGamesProofs/FixedPoint.lean \
	AlgebraicGamesProofs/Externality.lean \
	AlgebraicGamesProofs/CoarseGrain.lean \
	AlgebraicGamesProofs/Institutions.lean \
	AlgebraicGamesProofs/Rewiring.lean \
	AlgebraicGamesProofs/Observation.lean \
	AlgebraicGamesProofs/MixedGames.lean \
	AlgebraicGamesProofs/CooperativeGames.lean \
	AlgebraicGamesProofs/MechanismDesign.lean \
	AlgebraicGamesProofs/SocialChoice.lean

.PHONY: build audit shadows cache mdgen html pdf all clean

cache:
	lake exe cache get

build:
	lake build --wfail

audit: build
	lake env lean Audit.lean > .lake/audit.log
	python3 scripts/audit.py .lake/audit.log

shadows: build
	lake build Shadows --wfail
	python3 scripts/check_shadows.py

# --- Standalone rendering (no Lake/mdgen dependency) ---

mdgen: AlgebraicGamesProofs.md

AlgebraicGamesProofs.md: $(LEAN_FILES) lean2md.py
	python3 lean2md.py $(LEAN_FILES) > $@

html: AlgebraicGamesProofs.html

AlgebraicGamesProofs.html: AlgebraicGamesProofs.md style.css
	pandoc $< -o $@ \
		--standalone --toc \
		--mathjax \
		--css=style.css \
		--metadata title=$(TITLE) \
		--metadata author=$(AUTHOR) \
		--highlight-style=tango

pdf: AlgebraicGamesProofs.pdf

AlgebraicGamesProofs.pdf: AlgebraicGamesProofs.md header.tex
	pandoc $< -o $@ \
		--pdf-engine=lualatex \
		--toc \
		--metadata title=$(TITLE) \
		--metadata author=$(AUTHOR) \
		--highlight-style=tango \
		-H header.tex

all: mdgen html pdf

clean:
	rm -f AlgebraicGamesProofs.md AlgebraicGamesProofs.html AlgebraicGamesProofs.pdf
	lake clean
