.PHONY: check python-check lean-check pdfs all

check: python-check lean-check

python-check:
	cd code && uv run --locked pytest -q

lean-check:
	cd lean && lake build && lake env lean Audit.lean

pdfs:
	python3 notes/build.py

all: check pdfs
