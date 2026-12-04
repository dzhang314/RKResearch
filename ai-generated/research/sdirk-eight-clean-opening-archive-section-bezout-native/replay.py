"""Regenerate and freshly check one native exact-list Bézout gate."""
import argparse
import hashlib
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

P = Path(__file__).resolve().parent
PARENT = "95b589e0d1916051161e664ec30c72cb7690b161"
ENGINE = "ai-generated/research/sdirk-eight-clean-opening-archive-scalar-normalization-native/replay.py"
ENGINE_SHA = "e865abe8edd30f2473d809005e8dd66eb2fa8039fcc8fe06d11f72d8bb89119a"
RECEIPT = "ai-generated/research/sdirk-eight-clean-opening-g1-exact-section/section.json"
RECEIPT_SHA = "2c251248ea34be91b9c6a19a13a2aa2f6ed568e96808b83922b3cedb47d2e641"
GENERATOR_SHA = "d931118164e66b3c9b6ba6452d6bee189908d1c6d7b2cd8d14162ccf18455fbc"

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
            "SDIRK8CleanOpeningArchiveSectionBezout",
            "SDIRK8CleanOpeningArchiveSectionBezoutAudit",
        ]
        raw = blob(RECEIPT)
        assert hashlib.sha256(raw).hexdigest() == RECEIPT_SHA
        with TemporaryDirectory(prefix="g1-bezout-input-") as tmp:
            q = Path(tmp)/"section.json"
            q.write_bytes(raw)
            out = subprocess.check_output([sys.executable, "-B", str(P/"generate.py"), str(q)])
        assert out == sources[0].read_bytes()
        return sources

    fresh = engine["build"]

    def build(*args):
        fresh(*args)
        for row in (P/"REBUILT-OLEANS").read_text().splitlines():
            want, rel = row.split()
            assert engine["digest"](args[1]/rel) == want
        print("PASS: exact regenerated Bézout proof and three-name axiom audit")

    def report(*args, **kw):
        if args != ("PASS: four fresh modules and both exact standard-only audits",):
            print(*args, **kw)

    engine.update(load_rows=load_rows, build=build, print=report, __doc__=__doc__)
    engine["main"]()

if __name__ == "__main__":
    main()
