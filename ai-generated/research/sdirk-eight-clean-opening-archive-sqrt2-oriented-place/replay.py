"""Rebuild the prescribed valuation place and the original clean-opening ingress."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess

P = Path(__file__).resolve().parent
PARENT = "527ec8df37f4a57c81ae1639cd395b4e195b653e"
RESEARCH = Path("ai-generated/research")
PACKETS = {
    "sdirk-eight-clean-opening-archive-sqrt2-eliminant": "5cdb086e4b6d09a5b4fcc44d227c375055dc1f73c6942e43144b21d1878e8d43",
    "sdirk-eight-clean-opening-archive-sqrt2-physical": "c3acc1c96d35b26d7bb13ea5a07dc98ba549d4209d92470403e76a2882fa769d",
}
ENGINE = RESEARCH/"sdirk-eight-clean-opening-archive-scalar-normalization-native/replay.py"
ENGINE_SHA = "e865abe8edd30f2473d809005e8dd66eb2fa8039fcc8fe06d11f72d8bb89119a"
REL = Path("RKCert/ReviewedNative")
STEM = "SDIRK8CleanOpeningArchive"
LOCAL = ("ValuationChosenResidueIngress", STEM+"Sqrt2OrientedPlace", STEM+"Sqrt2OrientedPlaceAudit")
STOCK = {
    "RingTheory/Valuation/LocalSubring.olean": "3dc635ac5712319a1d54dcd7afd93672a8a1116fb8d8b386ef72aab9b5d204ff",
    "RingTheory/LocalRing/ResidueField/Basic.olean": "dc8f4458e24d49116976e41f5ad90faf42aa53fcd5c0e23c497b733510eb94c7",
    "RingTheory/Ideal/Quotient/Operations.olean": "057d7e8152688e466810de6e9ee4041d56e3eafb5d41668c04f8f5b51b513f19",
    "Algebra/Field/ZMod.olean": "e3ae19fe0e7b0869b4d7ceff0250f53d93d89785686b5c5211829bfafb5009aa",
    "Tactic/NormNum/Prime.olean": "da110590e8e3a9a729053e1e17601901a7a180eb5782360ae88dafc54afcf814",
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

    proof, objects = [], {}
    for n, want in PACKETS.items():
        pkg = RESEARCH/n
        index_bytes = read(pkg/"SHA256SUMS")
        assert digest(index_bytes)==want
        index = pairs(index_bytes)
        def checked(name):
            data = read(pkg/name)
            assert digest(data) == index[name], name
            return data
        for name in pairs(checked("COMPILE-ORDER")):
            if name.endswith("Audit.lean"):
                continue
            f = (repo/pkg/name).resolve()
            assert f.read_bytes() == checked(name), f
            proof.append(f)
        objects.update({name: h for name, h in pairs(checked("REBUILT-OLEANS")).items()
                        if not name.endswith("Audit.olean")})
    assert len(proof)==len(objects)==5

    def load_rows():
        proof_dirs = {P/"lean", (P/"../../lean/RKCert/ReviewedNative").resolve()}
        sources = []
        for name, want in pairs((P/"COMPILE-ORDER").read_bytes()).items():
            f = (P/name).resolve()
            assert f.parent in proof_dirs and engine["digest"](f) == want, f
            sources.append(f)
        assert [f.stem for f in sources] == list(LOCAL)
        return sources

    original_prepare = engine["prepare"]
    def prepare(repo, overlays, sources):
        stamp, artifacts = original_prepare(repo, overlays, [*proof, *sources])
        assert stamp["pinned_ancestor_sources"] == 2129
        assert stamp["repo_source_and_lock_sha256"] == "1133c3cc94d373aa9683249c0af556455e5294e54d3c01dbc8cd9715536c1a7d"
        assert stamp["ancestor_object_files"] == 10645
        assert stamp["ancestor_object_sha256"] == "5ce04c4ae2ad69f9723c8cbcf6df1050dcface5c74126dc26a9dcad58fff7774"
        for source in proof:
            stem = REL/source.stem
            obj = stem.with_suffix(".olean")
            base = next(b for b in overlays if (b/obj).is_file())
            assert engine["digest"](base/obj) == objects[obj.as_posix()], obj
            for ext in engine["ARTIFACT_SUFFIXES"]:
                path = stem.with_suffix(ext)
                key = path.as_posix()
                assert key not in artifacts and (base/path).is_file(), path
                artifacts[key] = (base/path).resolve()
        stamp["published_packet_manifests"] = PACKETS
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
        assert (args[1]/(STEM+"Sqrt2OrientedPlaceAudit.log")).read_bytes() == (P/"AXIOMS.out").read_bytes()
        print("PASS: prescribed coefficient place, original scope and exact four-name audit")

    def report(*args, **kw):
        if args != ("PASS: four fresh modules and both exact standard-only audits",):
            print(*args, **kw)

    engine.update(load_rows=load_rows, prepare=prepare, build=build, print=report, __doc__=__doc__)
    engine["main"]()


if __name__ == "__main__":
    main()
