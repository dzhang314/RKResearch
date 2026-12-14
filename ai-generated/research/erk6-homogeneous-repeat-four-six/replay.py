#!/usr/bin/env python3
"""Exact replay of the (4,6)-repeat restrictions, sharing the earlier setup."""
from hashlib import sha256
from pathlib import Path
from sys import argv

PINS = {
    "helper": ("verify-erk6-adjacent-terminal-double-clock-one.py",
               "f902153b9fc3eed7a207b1cd55a8324a113e6e204729719eeb6547d8ff429e26"),
    "v5": ("erk6-homogeneous-adjacent-terminal-double-finite-v5-check.py",
           "f5005b4b2e50e759fbf51cd51b93378cb5821ed1943d141a970a49f0f393bd8b"),
    "mod23": ("erk6-terminal-double-rank12-mod23-saturation-check.py",
              "1286d42980f4d10a587cad4fb5c69c80d832cd27cdd2888e428594fde6e7aaca"),
    "infinity": ("erk6-terminal-double-padic-infinity-check.py",
                 "737e30dc08942c47a65633fce9d2981bfafe7c61821bace3ee23140fc91bbc31"),
    "geometry": ("erk6-terminal-double-padic-finite-geometry-check.py",
                 "836b634d82858f4a7beed780170909c15d9bee5fb670cb1b33afa8bbf4ab6174"),
    "collisions": ("erk6-terminal-double-padic-clock-collisions-check.py",
                   "dbca0f487a085f20fce4370066986b2416f1f37e9f35531a376679501dc0efe5"),
    "reduction": ("erk6-homogeneous-repeat-four-six-reduction-check.py",
                  "38ad30f44d2e1df3d16f9d2c275691f63dc78a9f17574e50ff65c15218bdb1f2"),
    "zero-pair": ("erk6-homogeneous-repeat-four-six-zero-pair-check.py",
                  "b8dacb11fd540d531dc9ed373f0006333a92f4eab34744fa481074343b34c9c1"),
    "one-omission": ("erk6-homogeneous-repeat-four-six-one-omission-check.py",
                     "a3f3a0f0fe48b9331cb9628d187a04adf486ecb8f2ca5c7dabe2eee86f748f7f"),
    "clock-count": ("erk6-homogeneous-repeat-four-six-clock-count-check.py",
                    "0b3bf88d43b8c5262f67f4d8706ebb813d666d70962deba0f091e5de3fec9caf"),
    "rational": ("erk6-homogeneous-repeat-four-six-rational-check.py",
                 "cd7ebd9be166d295fa8a96b51bf5d4c5439cd53380cce049199fb8bd16a4f2a3"),
}
here = Path(__file__).resolve().parent
research = Path(argv[1]) if len(argv) == 2 else here.parent
adjacent = research / "erk6-homogeneous-adjacent-terminal-double"
src = {}
for key, (name, want) in PINS.items():
    folder = research if key == "helper" else here if key in ("reduction", "zero-pair", "one-omission", "clock-count", "rational") else adjacent
    raw = (folder / name).read_bytes()
    assert sha256(raw).hexdigest() == want, name
    src[key] = raw.decode("utf-8")

def run(key, ns, marker=None):
    code = src[key]
    if marker is not None:
        assert code.count(marker) == 1, key
        code = code.split(marker, 1)[0]
    exec(compile(code, PINS[key][0], "exec"), ns)

def setup():
    ns = {"__name__": "__main__"}
    run("helper", ns, "# Weight singularities (the same J numerators for every chronology).")
    run("v5", ns, "# One degree-preserving fiber")
    ns.update(MOD23_SOURCE=src["mod23"], INFINITY_SOURCE=src["infinity"],
              FINITE_GEOMETRY_SOURCE=src["geometry"])
    run("collisions", ns, "for label,H,case,")
    return ns

run("reduction", setup())
ns = setup()
run("reduction", ns, "H0=env['H'].exquo(co)")
run("zero-pair", ns)
ns = setup()
run("reduction", ns, "H0=env['H'].exquo(co)")
run("one-omission", ns)
ns = setup()
run("reduction", ns, "H0=env['H'].exquo(co)")
run("one-omission", ns, "K=s.GF(31);r,t")
run("clock-count", ns)
run("rational", ns)
print("PASS: scoped exclusions, clock count, and rational closure of the regular chart.")
