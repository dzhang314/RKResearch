"""Replay the fixed-cap signed archive word coefficient lemma."""
import argparse
import hashlib
from pathlib import Path
import subprocess

P = Path(__file__).resolve().parent
PARENT = "b967afbe03df8030dc7b5e0ee951acd98f193fab"
PREVIOUS = Path("ai-generated/research/integral-word-leading-coeff-native")
PREVIOUS_SHA = "9740d2c4e7bc373fea13d29e301459e25f847da642d36fe07ade880ab55d0763"
ENGINE = Path("ai-generated/research/sdirk-eight-clean-opening-archive-scalar-normalization-native/replay.py")
ENGINE_SHA = "e865abe8edd30f2473d809005e8dd66eb2fa8039fcc8fe06d11f72d8bb89119a"
REL = Path("RKCert/ReviewedNative")
STEM = "SDIRK8CleanOpeningArchiveSignedLeading"
STOCK = {
    "Algebra/Polynomial/Degree/Operations.olean": "5318586e256b42782f6df6696f01827a89713c8abfeee6ba23f213bbbb8ee019",
    "Tactic/Ring.olean": "a8692039dfd1a85e1a1f422f0f9d6ec69ccc4ba24e829b034f94c2e435e815f4",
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
    # The previously reviewed generic module is not recompiled here. Its
    # pinned archive source and verified five-file object family are inputs.
    generic_name = "IntegralWordLeadingCoeff"
    name = f"lean/{generic_name}.lean"
    pinned = checked(name)
    generic = repo/PREVIOUS/name
    if not generic.is_file():
        generic = repo/"ai-generated/lean"/REL/(generic_name+".lean")
    assert generic.read_bytes() == pinned, generic
    upstream_objects = pairs(checked("REBUILT-OLEANS"))

    def load_rows():
        proof_dirs = {P/"lean", (P/"../../lean/RKCert/ReviewedNative").resolve()}
        sources = []
        for name, want in pairs((P/"COMPILE-ORDER").read_bytes()).items():
            f = (P/name).resolve()
            assert f.parent in proof_dirs and engine["digest"](f) == want, f
            sources.append(f)
        assert [f.stem for f in sources] == [STEM, STEM+"Audit"]
        return sources

    original_prepare = engine["prepare"]
    def prepare(repo, overlays, sources):
        stamp, artifacts = original_prepare(repo, overlays, [generic, *sources])
        obj = (REL/generic_name).with_suffix(".olean")
        b = next(b for b in overlays if (b/obj).is_file())
        assert engine["digest"](b/obj) == upstream_objects[obj.as_posix()], obj
        for ext in engine["ARTIFACT_SUFFIXES"]:
            path = (REL/generic_name).with_suffix(ext)
            key = path.as_posix()
            assert key not in artifacts and (b/path).is_file(), path
            artifacts[key] = (b/path).resolve()
        stamp["published_fixed_cap_packet_sha256"] = PREVIOUS_SHA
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
        assert (args[1]/(STEM+"Audit.log")).read_bytes() == (P/"AXIOMS.out").read_bytes()
        print("PASS: signed archive top coefficient and exact two-name audit")

    def report(*args, **kw):
        if args != ("PASS: four fresh modules and both exact standard-only audits",):
            print(*args, **kw)

    engine.update(load_rows=load_rows, prepare=prepare, build=build, print=report, __doc__=__doc__)
    engine["main"]()


if __name__ == "__main__":
    main()
