from hashlib import sha256
from os import environ, pathsep
from pathlib import Path

here=Path(__file__).resolve().parent
roots=tuple(Path(s).resolve() for s in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep))
for line in (here/"FLOOR.tsv").read_text().splitlines():
    rel,h=line.split("\t")
    f=next(q.parent/rel for q in roots if (q.parent/rel).is_file()
           and sha256((q.parent/rel).read_bytes()).hexdigest()==h)
    if rel.endswith(".lean"):
        assert "theorem dirk_order14_charZero_field" in f.read_text()
    print(rel, h)
print("Unconditional width-19 floor statement and native theorem source pins verified; no Lean run.")
