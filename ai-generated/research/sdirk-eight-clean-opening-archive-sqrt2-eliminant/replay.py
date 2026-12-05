"""Rebuild the degree-preserving finite specialization and symbolic eliminant."""
import argparse
import hashlib
from pathlib import Path
import subprocess

P = Path(__file__).resolve().parent
PARENT = "4271d4deb9032a9ced9bbc8e078dd6bcff64bc7f"
ENGINE = "ai-generated/research/sdirk-eight-clean-opening-archive-scalar-normalization-native/replay.py"
ENGINE_SHA = "e865abe8edd30f2473d809005e8dd66eb2fa8039fcc8fe06d11f72d8bb89119a"
STEM = "SDIRK8CleanOpeningArchive"
LOCAL = ("OppositeTensorDegree", "SectionLead", "Sqrt2Section", "Sqrt2Eliminant", "Sqrt2EliminantAudit")
STOCK = {
    "Algebra/Polynomial/Coeff.olean": "b5d8d7b8cdcbdc4b51e0b34b5270204f536fe159b9f457763a28bc9a2dba4514",
    "NumberTheory/Zsqrtd/Basic.olean": "c2bd12c5412bdbe3b5f07797dadd53f91dd0efd4a446dceea8bef3f7b239a912",
    "Tactic/NormNum/Prime.olean": "da110590e8e3a9a729053e1e17601901a7a180eb5782360ae88dafc54afcf814",
}


def main():
    p = argparse.ArgumentParser(add_help=False)
    p.add_argument("--repo", type=Path, required=True)
    p.add_argument("--library-root", type=Path, required=True)
    a, _ = p.parse_known_args()
    repo = a.repo.resolve()
    src = subprocess.check_output(["git", "-C", str(repo), "show", f"{PARENT}:{ENGINE}"])
    assert hashlib.sha256(src).hexdigest() == ENGINE_SHA
    engine = {"__name__": "_pinned_ancestor_engine", "__file__": __file__}
    exec(compile(src, ENGINE, "exec"), engine)
    engine["COMMIT"] = PARENT
    mathlib = a.library_root/"mathlib/.lake/build/lib/lean/Mathlib"
    for f, want in STOCK.items():
        assert engine["digest"](mathlib/f) == want, f

    def load_rows():
        proof_dirs = {P/"lean", (P/"../../lean/RKCert/ReviewedNative").resolve()}
        sources = []
        for row in (P/"COMPILE-ORDER").read_text().splitlines():
            want, rel = row.split()
            f = (P/rel).resolve()
            assert f.parent in proof_dirs and engine["digest"](f) == want, f
            sources.append(f)
        assert [f.stem for f in sources] == [STEM+n for n in LOCAL]
        return sources

    fresh = engine["build"]

    def build(*args):
        fresh(*args)
        for row in (P/"REBUILT-OLEANS").read_text().splitlines():
            want, rel = row.split()
            assert engine["digest"](args[1]/rel) == want, rel
        assert (args[1]/(STEM+"Sqrt2EliminantAudit.log")).read_bytes() == (P/"AXIOMS.out").read_bytes()
        print("PASS: nonzero diagonal eliminant, five fresh modules and exact nine-declaration audit")

    def report(*args, **kw):
        if args != ("PASS: four fresh modules and both exact standard-only audits",):
            print(*args, **kw)

    engine.update(load_rows=load_rows, build=build, print=report, __doc__=__doc__)
    engine["main"]()


if __name__ == "__main__":
    main()
