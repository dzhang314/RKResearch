#!/usr/bin/env python3
"""Replay the adjacent terminal double exclusion from its sealed checker sources."""

from hashlib import sha256
from pathlib import Path
from sys import argv

PINS = {
    "clock-one": ("verify-erk6-adjacent-terminal-double-clock-one.py",
                  "f902153b9fc3eed7a207b1cd55a8324a113e6e204729719eeb6547d8ff429e26"),
    "v5": ("erk6-homogeneous-adjacent-terminal-double-finite-v5-check.py",
           "f5005b4b2e50e759fbf51cd51b93378cb5821ed1943d141a970a49f0f393bd8b"),
    "mod23": ("erk6-terminal-double-rank12-mod23-saturation-check.py",
              "1286d42980f4d10a587cad4fb5c69c80d832cd27cdd2888e428594fde6e7aaca"),
    "infinity": ("erk6-terminal-double-padic-infinity-check.py",
                 "737e30dc08942c47a65633fce9d2981bfafe7c61821bace3ee23140fc91bbc31"),
    "finite-geometry": ("erk6-terminal-double-padic-finite-geometry-check.py",
                        "836b634d82858f4a7beed780170909c15d9bee5fb670cb1b33afa8bbf4ab6174"),
    "collisions": ("erk6-terminal-double-padic-clock-collisions-check.py",
                   "dbca0f487a085f20fce4370066986b2416f1f37e9f35531a376679501dc0efe5"),
    "pivot": ("erk6-terminal-double-padic-pivot-guard-check.py",
              "556bdff9fce3fba0eef47c679ae7ce2185ec944e90e41248ccf04ee321c2f970"),
    "final": ("erk6-terminal-double-padic-final-guards-check.py",
              "0e959c774afefbfd020e09c3318d2fc6996d2f045688c0b74f750dd64d64814b"),
}


def replay(raw):
    source = {}
    for key, (name, wanted) in PINS.items():
        got = sha256(raw[key]).hexdigest()
        if got != wanted:
            raise ValueError(f"{name}: SHA-256 {got}, expected {wanted}")
        source[key] = raw[key].decode("utf-8")

    def run(key, ns, marker=None):
        code = source[key]
        if marker is not None:
            if code.count(marker) != 1:
                raise ValueError(f"{key}: prefix marker must occur exactly once")
            code = code.split(marker, 1)[0]
        else:
            print(f"=== {key} ===", flush=True)
        exec(compile(code, PINS[key][0], "exec"), ns)

    def empty():
        return {"__name__": "__main__"}

    def helper():
        ns = empty()
        run("clock-one", ns, "# Weight singularities (the same J numerators for every chronology).")
        return ns

    def symbolic():
        ns = helper()
        run("v5", ns, "# One degree-preserving fiber")
        ns.update(MOD23_SOURCE=source["mod23"], INFINITY_SOURCE=source["infinity"],
                  FINITE_GEOMETRY_SOURCE=source["finite-geometry"])
        return ns

    run("clock-one", empty())
    run("v5", helper())
    modulo = empty()
    run("mod23", modulo)
    sym = symbolic()
    assert sym["s"].expand(modulo["RE"] - sym["R"]) == 0
    for key in ("infinity", "finite-geometry", "collisions"):
        run(key, symbolic())
    setup = symbolic()
    run("collisions", setup, "for label,H,case,")
    assert setup["Rp"].content() == 1
    run("pivot", setup)
    run("final", setup)
    print("PASS: all exact inputs and the adjacent terminal-double exclusion replayed.")


if __name__ == "__main__":
    here = Path(__file__).resolve().parent
    if len(argv) > 2:
        raise SystemExit("usage: python replay.py [path-to-tracked-clock-one-helper]")
    helper_path = Path(argv[1]) if len(argv) == 2 else here.parent / PINS["clock-one"][0]
    replay({key: (helper_path if key == "clock-one" else here / name).read_bytes()
            for key, (name, _) in PINS.items()})
