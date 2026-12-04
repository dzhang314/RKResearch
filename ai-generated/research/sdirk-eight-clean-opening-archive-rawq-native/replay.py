"""Freshly check the two structural raw-cofactor bridge modules."""
import argparse
import hashlib
from pathlib import Path
import subprocess

P = Path(__file__).resolve().parent
PARENT = "fdfc87e532ae06d62c6e721142662514f7fd5043"
ENGINE = "ai-generated/research/sdirk-eight-clean-opening-archive-scalar-normalization-native/replay.py"
ENGINE_SHA = "e865abe8edd30f2473d809005e8dd66eb2fa8039fcc8fe06d11f72d8bb89119a"
STEM = "SDIRK8CleanOpeningArchiveRawQ"


def main():
    p = argparse.ArgumentParser(add_help=False)
    p.add_argument("--repo", type=Path, required=True)
    p.add_argument("--ancestor", type=Path, action="append", required=True)
    p.add_argument("--library-root", type=Path)
    a, _ = p.parse_known_args()
    repo = a.repo.resolve()
    roots = {"repo": [repo], "overlay": a.ancestor,
             "library": [a.library_root or repo/".lake/packages"]}
    src = subprocess.check_output(["git", "-C", str(repo), "show", f"{PARENT}:{ENGINE}"])
    assert hashlib.sha256(src).hexdigest() == ENGINE_SHA
    engine = {"__name__": "_pinned_ancestor_engine", "__file__": __file__}
    exec(compile(src, ENGINE, "exec"), engine)
    engine["COMMIT"] = PARENT
    for line in (P/"DIRECT-IMPORTS").read_text().splitlines():
        kind, want, rel = line.split()
        f = next(r/rel for r in roots[kind] if (r/rel).is_file())
        assert engine["digest"](f) == want, f

    def load_rows():
        proof_dirs = {P/"lean", (P/"../../lean/RKCert/ReviewedNative").resolve()}
        sources = []
        for row in (P/"COMPILE-ORDER").read_text().splitlines():
            want, rel = row.split()
            f = (P/rel).resolve()
            assert f.parent in proof_dirs and engine["digest"](f) == want, f
            sources.append(f)
        assert [f.stem for f in sources] == [STEM+n for n in ("Circuit", "Residue", "Audit")]
        return sources

    fresh = engine["build"]

    def build(*args):
        fresh(*args)
        for row in (P/"REBUILT-OLEANS").read_text().splitlines():
            want, rel = row.split()
            assert engine["digest"](args[1]/rel) == want
        assert (args[1]/(STEM+"Audit.log")).read_bytes() == (P/"AXIOMS.out").read_bytes()
        print("PASS: two exact raw-cofactor proof objects and two-declaration standard-only audit")

    def report(*args, **kw):
        if args != ("PASS: four fresh modules and both exact standard-only audits",):
            print(*args, **kw)

    engine.update(load_rows=load_rows, build=build, print=report, __doc__=__doc__)
    engine["main"]()


if __name__ == "__main__":
    main()
