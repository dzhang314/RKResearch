"""Rebuild the full opposite-opening degree and the fixed Sylvester size."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess

P = Path(__file__).resolve().parent
PARENT = "c2a5f0964ac2edf8bf4dc490c426ab3525e73a80"
PREVIOUS = Path("ai-generated/research/sdirk-eight-clean-opening-archive-sqrt2-eliminant")
PREVIOUS_SHA = "5cdb086e4b6d09a5b4fcc44d227c375055dc1f73c6942e43144b21d1878e8d43"
ENGINE = Path("ai-generated/research/sdirk-eight-clean-opening-archive-scalar-normalization-native/replay.py")
ENGINE_SHA = "e865abe8edd30f2473d809005e8dd66eb2fa8039fcc8fe06d11f72d8bb89119a"
REL = Path("RKCert/ReviewedNative")
STEM = "SDIRK8CleanOpeningArchive"
PROOFS = ("OppositeTensorDegree", "SectionLead", "Sqrt2Section", "Sqrt2Eliminant")
STOCK = {
    "Algebra/Polynomial/Degree/Domain.olean": "ff4a2d2d5f170770acbff3668682cdd171b3d920b74764d2a37d3d4dc9badbe1",
    "Data/List/GetD.olean": "a06912cf5a0177a58af0e9bba164cccfef0bc66a1ea76d7afe743fa3f09a2d60",
    "Data/ZMod/Basic.olean": "ffcf1a81e7b8c84c22a19043b6339af62dbb65fc10003b0397afb88b69f924f5",
    "Tactic/FinCases.olean": "1271d87647c93114aae7c6ba99e16248dd0b29a69cc90d0a5d541e183cbe513f",
}


def pairs(data):
    return {name: pin for pin, name in (row.split() for row in data.decode().splitlines())}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def main():
    parser = argparse.ArgumentParser(add_help=False)
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--library-root", type=Path, required=True)
    args, _ = parser.parse_known_args()
    repo = args.repo.resolve()
    git = ["git", "-C", str(repo)]
    def read(path):
        return subprocess.check_output([*git, "show", f"{PARENT}:{path}"])
    src = read(ENGINE)
    assert digest(src) == ENGINE_SHA
    engine = {"__name__": "_pinned_ancestor_engine", "__file__": __file__}
    exec(compile(src, str(ENGINE), "exec"), engine)
    engine["COMMIT"] = PARENT
    mathlib = args.library_root/"mathlib/.lake/build/lib/lean/Mathlib"
    for f, want in STOCK.items():
        assert engine["digest"](mathlib/f) == want, f

    index = read(PREVIOUS/"SHA256SUMS")
    assert digest(index) == PREVIOUS_SHA
    upstream = pairs(index)

    def checked(name):
        data = read(PREVIOUS/name)
        assert digest(data) == upstream[name], name
        return data

    upstream_objects = pairs(checked("REBUILT-OLEANS"))
    upstream_ancestor = json.loads(checked("ANCESTOR-LOCK.json"))
    del upstream_ancestor["lean_executable_sha256"]
    upstream_ancestor["public_parent"] = PARENT
    upstream_sources = []
    for suffix in PROOFS:
        name = f"lean/{STEM}{suffix}.lean"
        f = repo/PREVIOUS/name
        assert f.read_bytes() == checked(name), f
        upstream_sources.append(f)

    def load_rows():
        proof_dirs = {P/"lean", (P/"../../lean/RKCert/ReviewedNative").resolve()}
        sources = []
        for name, want in pairs((P/"COMPILE-ORDER").read_bytes()).items():
            f = (P/name).resolve()
            assert f.parent in proof_dirs and engine["digest"](f) == want, f
            sources.append(f)
        assert [f.stem for f in sources] == [STEM+n for n in ("RawCofactorDegree", "Sqrt2I3Degree", "Sqrt2I3DegreeAudit")]
        return sources

    original_prepare = engine["prepare"]
    def prepare(repo, overlays, sources):
        stamp, artifacts = original_prepare(repo, overlays, [*upstream_sources, *sources])
        assert stamp == upstream_ancestor, (stamp, upstream_ancestor)
        for source in upstream_sources:
            stem = REL/source.stem
            obj = stem.with_suffix(".olean")
            base = next(b for b in overlays if (b/obj).is_file())
            assert engine["digest"](base/obj) == upstream_objects[obj.as_posix()], obj
            for ext in engine["ARTIFACT_SUFFIXES"]:
                path = stem.with_suffix(ext)
                key = path.as_posix()
                assert key not in artifacts and (base/path).is_file(), path
                artifacts[key] = (base/path).resolve()
        stamp["published_eliminant_packet_sha256"] = PREVIOUS_SHA
        stamp["ancestor_object_files"] = len(artifacts)
        stamp["ancestor_object_sha256"] = engine["aggregate"]({
            n:engine["digest"](f) for n,f in artifacts.items()
        })
        return stamp, artifacts

    fresh = engine["build"]
    def build(*args):
        fresh(*args)
        for name, want in pairs((P/"REBUILT-OLEANS").read_bytes()).items():
            assert engine["digest"](args[1]/name) == want, name
        assert (args[1]/(STEM+"Sqrt2I3DegreeAudit.log")).read_bytes() == (P/"AXIOMS.out").read_bytes()
        print("PASS: exact opposite-opening degree 252, fixed resultant size and exact audit")

    def report(*args, **kw):
        if args != ("PASS: four fresh modules and both exact standard-only audits",):
            print(*args, **kw)

    engine.update(load_rows=load_rows, prepare=prepare, build=build, print=report, __doc__=__doc__)
    engine["main"]()


if __name__ == "__main__":
    main()
