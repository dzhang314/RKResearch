"""Replay the three archive-section-map proof leaves and their audit using the pinned parent replay engine."""
import argparse
import hashlib
from pathlib import Path
import subprocess

P = Path(__file__).resolve().parent
PARENT = "95b589e0d1916051161e664ec30c72cb7690b161"
ENGINE = "ai-generated/research/sdirk-eight-clean-opening-archive-scalar-normalization-native/replay.py"
ENGINE_SHA = "e865abe8edd30f2473d809005e8dd66eb2fa8039fcc8fe06d11f72d8bb89119a"

def main():
    parser = argparse.ArgumentParser(add_help=False)
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--ancestor", type=Path, required=True, action="append")
    parser.add_argument("--library-root", type=Path)
    args, _ = parser.parse_known_args()
    roots = {
        "repo": [args.repo],
        "overlay": args.ancestor,
        "library": [args.library_root or args.repo / ".lake/packages"],
    }
    for row in (P / "DIRECT-IMPORTS").read_text().splitlines():
        kind, hash_, rel = row.split()
        f = Path(rel)
        assert not f.is_absolute() and ".." not in f.parts, f
        path = next((root / f for root in roots[kind] if (root / f).is_file()), None)
        assert path, row
        with path.open("rb") as f:
            assert hashlib.file_digest(f, "sha256").hexdigest() == hash_, row
    source = subprocess.check_output(["git", "-C", str(args.repo), "show", f"{PARENT}:{ENGINE}"])
    assert hashlib.sha256(source).hexdigest() == ENGINE_SHA
    engine = {"__name__": "_pinned_replay_engine", "__file__": __file__}
    exec(compile(source, ENGINE, "exec"), engine)
    engine["COMMIT"] = PARENT

    def load_rows():
        result = []
        dirs = {P / "lean", (P / "../../lean/RKCert/ReviewedNative").resolve()}
        for line in (P / "COMPILE-ORDER").read_text().splitlines():
            want, rel = line.split()
            f = (P / rel).resolve()
            assert f.parent in dirs and engine["digest"](f) == want, f
            result.append(f)
        assert len(result) == len({p.name for p in result}) == 4
        return result

    fresh = engine["build"]

    def build(*args):
        fresh(*args)
        for row in (P / "REBUILT-OLEANS").read_text().splitlines():
            h, name = row.split()
            assert engine["digest"](args[1] / name) == h, name
        print("PASS: all four objects and the exact five-name standard-only audit")

    def report(*args, **kw):
        if args != ("PASS: four fresh modules and both exact standard-only audits",):
            print(*args, **kw)

    engine.update(load_rows=load_rows, build=build, print=report, __doc__=__doc__)
    engine["main"]()

if __name__ == "__main__":
    main()
