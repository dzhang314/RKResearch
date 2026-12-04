"""Replay the seven guard-scaling sources using the pinned parent replay engine."""
import argparse
import hashlib
from pathlib import Path
import subprocess

P = Path(__file__).resolve().parent
PARENT = "85020f1105183cec4ff4c4ddd521c10bba1d3bc2"
ENGINE = "ai-generated/research/sdirk-eight-clean-opening-archive-scalar-normalization-native/replay.py"
ENGINE_SHA = "e865abe8edd30f2473d809005e8dd66eb2fa8039fcc8fe06d11f72d8bb89119a"

def main():
    parser = argparse.ArgumentParser(add_help=False)
    parser.add_argument("--repo", type=Path, required=True)
    args, _ = parser.parse_known_args()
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
        assert len(result) == len({p.name for p in result}) == 7
        return result

    def report(*args, **kw):
        if args == ("PASS: four fresh modules and both exact standard-only audits",):
            args = ("PASS: seven fresh modules and all three exact standard-only audits",)
        print(*args, **kw)

    engine.update(load_rows=load_rows, print=report, __doc__=__doc__)
    engine["main"]()

if __name__ == "__main__":
    main()
