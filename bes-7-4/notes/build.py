"""Compile one or all notes twice and check the page map used in STATUS.md."""

import argparse
import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent
NOTES = {
    "00_resumen/summary": 4,
    "01_enlaces/links": 6,
    "02_matrices/matrices": 6,
    "03_autoespacios/eigenspaces": 10,
}


def build(name, pages):
    source = (ROOT / name).with_suffix(".tex")
    env = dict(
        os.environ, SOURCE_DATE_EPOCH="1797638400", FORCE_SOURCE_DATE="1", TZ="UTC"
    )
    with tempfile.TemporaryDirectory() as out:
        for _ in range(2):
            run = subprocess.run(
                [
                    "pdflatex",
                    "-halt-on-error",
                    "-interaction=nonstopmode",
                    "-file-line-error",
                    "-no-shell-escape",
                    f"-output-directory={out}",
                    source.name,
                ],
                check=False,
                cwd=source.parent,
                env=env,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
            )
            output = run.stdout.decode("utf-8", "replace")
            if run.returncode:
                raise SystemExit(output[-3000:])
        log = Path(out, source.stem + ".log").read_text(errors="replace")
        counts = re.findall(r"\((\d+) pages?,", log)
        problems = [
            line
            for line in log.splitlines()
            if any(
                token in line
                for token in (
                    "Overfull",
                    "Missing character:",
                    "undefined references",
                    "multiply defined",
                )
            )
        ]
        if not counts or int(counts[-1]) != pages or problems:
            raise SystemExit(
                f"{name}: expected {pages} pages, saw {counts}.\n" + "\n".join(problems)
            )
        shutil.copyfile(Path(out, source.stem + ".pdf"), source.with_suffix(".pdf"))
        print(f"{name}.pdf  {pages} pages")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--note", choices=["00", "01", "02", "03"])
    choice = parser.parse_args().note
    for name, pages in NOTES.items():
        if choice is None or name.startswith(choice):
            build(name, pages)
