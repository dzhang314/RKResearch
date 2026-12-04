"""Regenerate and freshly check the actual fixed-diagonal clock section."""
import argparse
import hashlib
from pathlib import Path
import subprocess
import sys

P = Path(__file__).resolve().parent
PARENT = "0107abfc7e2924e2a11d44f0804c6f224f74d05f"
ENGINE = "ai-generated/research/sdirk-eight-clean-opening-archive-scalar-normalization-native/replay.py"
ENGINE_SHA = "e865abe8edd30f2473d809005e8dd66eb2fa8039fcc8fe06d11f72d8bb89119a"
GENERATOR_SHA = "b4545654f1dcaa0eb22c510c842aa6fb3cd06d4d22f789d7b3abc60473e6480b"

def main():
    p = argparse.ArgumentParser(add_help=False)
    p.add_argument("--repo", type=Path, required=True)
    p.add_argument("--ancestor", type=Path, action="append", required=True)
    p.add_argument("--library-root", type=Path)
    a, _ = p.parse_known_args()
    repo = a.repo.resolve()
    roots = {"repo": [repo], "overlay": a.ancestor,
        "library": [a.library_root or repo/".lake/packages"]}

    def blob(rel):
        return subprocess.check_output(["git", "-C", str(repo), "show", f"{PARENT}:{rel}"])

    src = blob(ENGINE)
    assert hashlib.sha256(src).hexdigest() == ENGINE_SHA
    engine = {"__name__": "_pinned_ancestor_engine", "__file__": __file__}
    exec(compile(src, ENGINE, "exec"), engine)
    engine["COMMIT"] = PARENT
    for line in (P/"DIRECT-IMPORTS").read_text().splitlines():
        kind, want, rel = line.split()
        f = next(root/rel for root in roots[kind] if (root/rel).is_file())
        assert engine["digest"](f) == want, f
    assert engine["digest"](P/"generate.py") == GENERATOR_SHA

    def load_rows():
        sources = []
        for row in (P/"COMPILE-ORDER").read_text().splitlines():
            want, rel = row.split()
            f = (P/rel).resolve()
            assert f.parent in {P/"lean", (P/"../../lean/RKCert/ReviewedNative").resolve()}, f
            assert engine["digest"](f) == want
            sources.append(f)
        assert [f.stem for f in sources] == [
            "IntegerFixedFirstCircuit",
            "SDIRK8CleanOpeningArchiveSectionClockMatch",
            "SDIRK8CleanOpeningArchiveSectionClockMatchAudit",
        ]
        out = subprocess.check_output([sys.executable, "-B", str(P/"generate.py"), str(repo)])
        assert out == sources[1].read_bytes()
        return sources

    fresh = engine["build"]

    def build(*args):
        fresh(*args)
        for row in (P/"REBUILT-OLEANS").read_text().splitlines():
            want, rel = row.split()
            assert engine["digest"](args[1]/rel) == want
        print("PASS: exact regenerated actual clock-section proof, generic helper and three-name standard audit")

    def report(*args, **kw):
        if args != ("PASS: four fresh modules and both exact standard-only audits",):
            print(*args, **kw)

    engine.update(load_rows=load_rows, build=build, print=report, __doc__=__doc__)
    engine["main"]()

if __name__ == "__main__":
    main()
