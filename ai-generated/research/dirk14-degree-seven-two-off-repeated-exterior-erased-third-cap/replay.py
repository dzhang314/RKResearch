#!/usr/bin/env python3
"""Pin the raw diffuse ingress and rerun the actual centered fourth condition."""
import contextlib
from hashlib import sha256
import io
from pathlib import Path
from runpy import run_path

here=Path(__file__).resolve().parent.parent
pins={
    "dirk14-degree-seven-five-shared-first-off-timing":
        "e5200c7fd35ac57b6aa10b159d5ab6fcf9d04cf15268fbd512c156cea24f979f",
    "dirk14-degree-seven-five-shared-usable-donor-lemma":
        "ac8565985b930a520e7d0610077c7c78faf984d7a329c173d0c395777ebde728",
    "dirk14-degree-seven-two-off-repeated-exterior-final-old-cap":
        "3c5d1970681250ddbc9010ffcef1abb609658858c562595be03066743d316309",
    "dirk14-lobatto-erased-third-centered-fourth-cap":
        "58fc8b2fbd21319fe1b3a65c497edf5bef2dcfcb511a3749dca6d6c560b6043a",
}
for leaf,wanted in pins.items():
    path=here/leaf
    assert sha256((path/"SHA256SUMS").read_bytes()).hexdigest()==wanted
    for line in (path/"SHA256SUMS").read_text().splitlines():
        sh,file=line.split("  ")
        assert sha256((path/file).read_bytes()).hexdigest()==sh
path=here/"dirk14-lobatto-erased-third-centered-fourth-cap"
out=io.StringIO()
with contextlib.redirect_stdout(out):
    run_path(str(path/"replay.py"))
assert out.getvalue()==(path/"expected.txt").read_text()
print("Raw diffuse flag pins match; all 840 actual erased-third fourth-read exclusions replay.")
