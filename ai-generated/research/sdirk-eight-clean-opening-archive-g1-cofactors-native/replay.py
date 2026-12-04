"""Regenerate and check all finite raw fits and primitive-cofactor cancellation."""
import argparse
import hashlib
from pathlib import Path
import subprocess
import sys

P = Path(__file__).resolve().parent
PARENT = "28881c31a673ec9bfaa53a69bbe6bcc0a3079380"
ENGINE = "ai-generated/research/sdirk-eight-clean-opening-archive-scalar-normalization-native/replay.py"
ENGINE_SHA = "e865abe8edd30f2473d809005e8dd66eb2fa8039fcc8fe06d11f72d8bb89119a"
STEM = "SDIRK8CleanOpeningArchive"
Q0_GENERATOR = "ai-generated/research/sdirk-eight-clean-opening-archive-rawq-q0-native/generate.py"
GENERATOR_SHA = "8bbec402a0df4705b424a1f5c01d5c0ea3aa84e920387643adcea12bda092bc2"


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
        assert [f.stem for f in sources] == [STEM+n for n in (
            "RawQFitGlue", "RawQ1Fit", "RawQ2Fit", "RawQ3Fit", "G1Cofactors", "G1CofactorsAudit",
        )]
        generator = P/"generate-rest.py"
        assert engine["digest"](generator) == GENERATOR_SHA
        for i in (1, 2, 3):
            regenerated = subprocess.check_output([
                sys.executable, "-B", str(generator), str(repo), str(repo/Q0_GENERATOR), str(i),
            ])
            assert regenerated == sources[i].read_bytes()
        return sources

    fresh = engine["build"]

    def build(*args):
        fresh(*args)
        for row in (P/"REBUILT-OLEANS").read_text().splitlines():
            want, rel = row.split()
            assert engine["digest"](args[1]/rel) == want
        assert (args[1]/(STEM+"G1CofactorsAudit.log")).read_bytes() == (P/"AXIOMS.out").read_bytes()
        print("PASS: regenerated raw fits, primitive cofactor assembly, and exact eight-declaration audit")

    def report(*args, **kw):
        if args != ("PASS: four fresh modules and both exact standard-only audits",):
            print(*args, **kw)

    engine.update(load_rows=load_rows, build=build, print=report, __doc__=__doc__)
    engine["main"]()


if __name__ == "__main__":
    main()
