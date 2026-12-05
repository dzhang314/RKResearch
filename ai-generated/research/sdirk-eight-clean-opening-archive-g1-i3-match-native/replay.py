"""Regenerate and check the actual modular finite section."""
import argparse
import hashlib
from pathlib import Path
import subprocess
import sys

P = Path(__file__).resolve().parent
PARENT = "de551dd6136814594463969f068c3b34da89c228"
ENGINE = "ai-generated/research/sdirk-eight-clean-opening-archive-scalar-normalization-native/replay.py"
ENGINE_SHA = "e865abe8edd30f2473d809005e8dd66eb2fa8039fcc8fe06d11f72d8bb89119a"
STEM = "SDIRK8CleanOpeningArchive"
STARTS = (40,72,104,136,168,200,232)
GROUP_STEMS = tuple(f"I3Chunk{k:03d}" for k in STARTS)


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
            "I3Grid", "I3ChunkPilot", "I3ChunkPilotMerge",
            *GROUP_STEMS, "G1I3Match", "G1I3MatchAudit",
        )]
        numeric, order, final = (P/n for n in ("generate.py", "NUMERIC-ORDER", "generate-final.py"))
        assert engine["digest"](numeric) == "5a0939fb455a73cd78efbebe32b13f13f89adc93bc3a57b3a5e358a2b4336ebd"
        assert engine["digest"](order) == "484059e98945a3e8c7602d95880681185215de0a01df86b5906940a9202f7d50"
        assert engine["digest"](final) == "2e09f349eb780b20c4cd332b3ff83aaa83522a8e1c654ba58072bbc08a35cd3c"
        for k, f in zip(STARTS, sources[3:-2], strict=True):
            generated = subprocess.check_output([sys.executable, "-B", str(numeric), str(k)])
            assert generated == f.read_bytes(), f
        generated = subprocess.check_output([sys.executable, "-B", str(final), str(numeric), str(order)])
        assert generated == sources[-2].read_bytes()
        return sources

    fresh = engine["build"]

    def build(*args):
        fresh(*args)
        for row in (P/"REBUILT-OLEANS").read_text().splitlines():
            want, rel = row.split()
            assert engine["digest"](args[1]/rel) == want
        assert (args[1]/(STEM+"G1I3MatchAudit.log")).read_bytes() == (P/"AXIOMS.out").read_bytes()
        print("PASS: actual finite section, exact regenerated sources and nine-declaration standard-only audit")

    def report(*args, **kw):
        if args != ("PASS: four fresh modules and both exact standard-only audits",):
            print(*args, **kw)

    engine.update(load_rows=load_rows, build=build, print=report, __doc__=__doc__)
    engine["main"]()


if __name__ == "__main__":
    main()
