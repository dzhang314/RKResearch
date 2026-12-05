"""Replay the diagonal degree ledger of the actual raw opposite-leading incidence."""
import argparse
import hashlib
from pathlib import Path
import subprocess

P = Path(__file__).resolve().parent
PARENT = "c43c14dd729b4d2b5fb4852214e6e8a235132b4a"
PREVIOUS = (
    ("integral-word-leading-coeff-native", "9740d2c4e7bc373fea13d29e301459e25f847da642d36fe07ade880ab55d0763",
     "IntegralWordLeadingCoeff", "published_fixed_cap_packet_sha256"),
    ("sdirk-eight-clean-opening-archive-signed-leading-native", "ff8a8b5829127185388a9051597ca7c2fc8636a398d2a71d21988e379e6ddd03",
     "SDIRK8CleanOpeningArchiveSignedLeading", "published_signed_packet_sha256"),
    ("sdirk-eight-clean-opening-archive-balanced-leading-native", "1425b10c7b029d3a53c354a97ad6af179e10678d3766b51bf8c2d57e3b9b4385",
     "PolynomialFixedCapRead", "published_balanced_packet_sha256"),
    ("sdirk-eight-clean-opening-archive-balanced-leading-native", "1425b10c7b029d3a53c354a97ad6af179e10678d3766b51bf8c2d57e3b9b4385",
     "SDIRK8CleanOpeningArchiveBalancedLeading", "published_balanced_packet_sha256"),
    ("sdirk-eight-clean-opening-archive-raw-leading-native", "840d1911ccd1d2bc91327c382e1b31cf47e2685e701ea21858e0db3e06d1b158",
     "PolynomialFixedCapBilinear", "published_raw_packet_sha256"),
    ("sdirk-eight-clean-opening-archive-raw-leading-native", "840d1911ccd1d2bc91327c382e1b31cf47e2685e701ea21858e0db3e06d1b158",
     "SDIRK8CleanOpeningArchiveRawLeading", "published_raw_packet_sha256"),
    ("sdirk-eight-clean-opening-archive-nodal-leading-native", "b3ecdfe7f9716e59763b6c048884d4b06235cf4ab820a2145aa0cf08fe2c0bf5",
     "SDIRK8CleanOpeningArchiveDeckLeading", "published_nodal_packet_sha256"),
    ("sdirk-eight-clean-opening-archive-nodal-leading-native", "b3ecdfe7f9716e59763b6c048884d4b06235cf4ab820a2145aa0cf08fe2c0bf5",
     "SDIRK8CleanOpeningArchiveNodalLeading", "published_nodal_packet_sha256"),
    ("sdirk-eight-clean-opening-archive-row-leading-native", "de2c5b1d6f4d2eff8aaff6aae686e88b08cd5bce4f2180c1b2dbc4b821c5d065",
     "SDIRK8CleanOpeningArchiveRearLeading", "published_row_packet_sha256"),
    ("sdirk-eight-clean-opening-archive-row-leading-native", "de2c5b1d6f4d2eff8aaff6aae686e88b08cd5bce4f2180c1b2dbc4b821c5d065",
     "SDIRK8CleanOpeningArchiveRowLeading", "published_row_packet_sha256"),
    ("sdirk-eight-clean-opening-archive-i3-leading-native", "6d31f82abc18c8cf33b5cda5263cfb017d113762110528125b9cff5e75032049",
     "SDIRK8CleanOpeningArchiveI3Leading", "published_i3_packet_sha256"),
)
ENGINE = Path("ai-generated/research/sdirk-eight-clean-opening-archive-scalar-normalization-native/replay.py")
ENGINE_SHA = "e865abe8edd30f2473d809005e8dd66eb2fa8039fcc8fe06d11f72d8bb89119a"
REL = Path("RKCert/ReviewedNative")
STEM = "SDIRK8CleanOpeningArchiveLeadingDiagonal"
STOCK = {
    "Algebra/Polynomial/Degree/Operations.olean": "5318586e256b42782f6df6696f01827a89713c8abfeee6ba23f213bbbb8ee019",
    "Algebra/Polynomial/Eval/Degree.olean": "c6273fbda577dbc3c9377b21ed41b78100ca6e0d4f0f6cb2d0fb9f0ced1136d4",
    "Tactic/FinCases.olean": "1271d87647c93114aae7c6ba99e16248dd0b29a69cc90d0a5d541e183cbe513f",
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

    upstream = []
    for name, sha, stem, lock_key in PREVIOUS:
        base = Path("ai-generated/research")/name
        index = read(base/"SHA256SUMS")
        assert digest(index) == sha
        manifest = pairs(index)
        def checked(rel):
            data = read(base/rel)
            assert digest(data) == manifest[rel], rel
            return data
        rel = f"lean/{stem}.lean"
        pinned = checked(rel)
        source = repo/base/rel
        if not source.is_file():
            source = repo/"ai-generated/lean"/REL/(stem+".lean")
        assert source.read_bytes() == pinned, source
        obj = (REL/stem).with_suffix(".olean")
        upstream.append((source,obj,pairs(checked("REBUILT-OLEANS"))[obj.as_posix()],lock_key,sha))

    def load_rows():
        proof_dirs = {P/"lean", (P/"../../lean/RKCert/ReviewedNative").resolve()}
        sources = []
        for name, want in pairs((P/"COMPILE-ORDER").read_bytes()).items():
            f = (P/name).resolve()
            assert f.parent in proof_dirs and engine["digest"](f) == want, f
            sources.append(f)
        assert [f.stem for f in sources] == [STEM+n for n in ("CalibrationDegree","DeckDegree","I3Degree","DegreeAudit")]
        return sources

    original_prepare = engine["prepare"]
    def prepare(repo, overlays, sources):
        stamp, artifacts = original_prepare(repo, overlays, [*[a[0] for a in upstream], *sources])
        for source, obj, pin, lock_key, sha in upstream:
            b = next(b for b in overlays if (b/obj).is_file())
            assert engine["digest"](b/obj) == pin, obj
            for ext in engine["ARTIFACT_SUFFIXES"]:
                path = (REL/source.stem).with_suffix(ext)
                key = path.as_posix()
                assert key not in artifacts and (b/path).is_file(), path
                artifacts[key] = (b/path).resolve()
            stamp[lock_key] = sha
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
        assert (args[1]/(STEM+"DegreeAudit.log")).read_bytes() == (P/"AXIOMS.out").read_bytes()
        print("PASS: actual diagonal degree of opposite-leading raw incidence, exact ten-name audit")

    def report(*args, **kw):
        if args != ("PASS: four fresh modules and both exact standard-only audits",):
            print(*args, **kw)

    engine.update(load_rows=load_rows, prepare=prepare, build=build, print=report, __doc__=__doc__)
    engine["main"]()


if __name__ == "__main__":
    main()
