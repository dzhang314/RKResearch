"""Replay the degree and point foundations, each on its own import closure."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess

P = Path(__file__).resolve().parent
ENGINE = "ai-generated/research/sdirk-eight-clean-opening-archive-scalar-normalization-native/replay.py"
ENGINE_SHA = "e865abe8edd30f2473d809005e8dd66eb2fa8039fcc8fe06d11f72d8bb89119a"


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("lane", choices=("degree", "points", "audit"))
    p.add_argument("--repo", type=Path, required=True)
    p.add_argument("--ancestor", type=Path, action="append", required=True)
    p.add_argument("--lean", type=Path, required=True)
    p.add_argument("--library-root", type=Path)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--verify-only", action="store_true")
    mode.add_argument("--output", type=Path)
    a = p.parse_args()
    repo, lean = a.repo.resolve(), a.lean.resolve()
    ancestors = [b.resolve() for b in a.ancestor]
    libs = (a.library_root or repo/".lake/packages").resolve()
    locks = json.loads((P/"LOCK.json").read_text())
    lane = locks["lanes"][a.lane]
    old = subprocess.check_output(["git", "-C", str(repo), "show",
                                   f"{locks['public_parent']}:{ENGINE}"])
    assert hashlib.sha256(old).hexdigest() == ENGINE_SHA
    e = {"__name__": "_pinned_ancestor_engine", "__file__": __file__}
    exec(compile(old, ENGINE, "exec"), e)
    e["COMMIT"] = locks["public_parent"]
    e["P"] = P/a.lane
    read = e["digest"]
    assert read(lean) == locks["lean_executable_sha256"]
    for line in (P/"SHA256SUMS").read_text().splitlines():
        pin, path = line.split(maxsplit=1)
        assert read(P/path) == pin, path
    names = lane["build"]
    imports = lane.get("import", [])
    paths = {}
    for n in names+imports:
        rel, sh, _ = locks["proof_sources"][n]
        f = (P/rel).resolve()
        proof_dirs = {P/"lean", (P/"../../lean/RKCert/ReviewedNative").resolve()}
        assert f.parent in proof_dirs and f.stem == n and read(f) == sh, f
        paths[n] = f
    stamp, artifacts = e["prepare"](repo, ancestors, [paths[n] for n in names+imports])
    assert stamp == lane["lock"], stamp
    stock = libs/"mathlib/.lake/build/lib/lean"
    if a.lane == "degree":
        for n, oh in locks["degree_stock_objects"].items():
            assert read(stock/(n+".olean")) == oh, n
    direct = locks["direct_public_objects"]["degree" if a.lane == "degree" else "points"]
    for n, oh in direct.items():
        assert read(artifacts[f"RKCert/ReviewedNative/{n}.olean"]) == oh, n
    for n in imports:
        stem = f"RKCert/ReviewedNative/{n}"
        b = next(b for b in ancestors if (b/(stem+".olean")).is_file())
        assert read(b/(stem+".olean")) == locks["proof_sources"][n][2], n
        if (b/(stem+".lean")).is_file():
            assert read(b/(stem+".lean")) == locks["proof_sources"][n][1], n
        for ext in e["ARTIFACT_SUFFIXES"]:
            rel = stem+ext
            artifacts[rel] = (b/rel).resolve(strict=True)
    if imports:
        joined = e["aggregate"]({n:read(f) for n,f in artifacts.items()})
        assert [len(artifacts),joined] == locks["audit_with_proof_objects"]
    if a.verify_only:
        print("PASS exact pinned ancestry:", a.lane)
        return
    actual_libs = sorted(libs.glob("*/.lake/build/lib/lean"))
    assert len(actual_libs) >= 8
    def report(*args, **kwargs):
        if args != ("PASS: four fresh modules and both exact standard-only audits",):
            print(*args, **kwargs)
    e["print"] = report
    out = a.output.resolve()
    assert not out.exists(), out
    e["build"](lean,out,actual_libs,artifacts,[paths[n] for n in names])
    for n in names:
        assert read(out/f"RKCert/ReviewedNative/{n}.olean") == locks["proof_sources"][n][2], n
    if imports:
        assert (out/(names[0]+".log")).read_bytes() == (P/"AXIOMS.out").read_bytes()
    print("PASS exact rebuilt objects:", a.lane)


if __name__ == "__main__":
    main()
