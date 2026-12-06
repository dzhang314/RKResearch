#!/usr/bin/env python3
"""Replay the generic signed integer radix prefix proof, with its two exact public source parents."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tempfile

P = Path(__file__).resolve().parent
REL = Path("RKCert/ReviewedNative")


def digest(b):
    return sha256(b).hexdigest()


def h(p):
    return digest(p.read_bytes())


def read_rows(p):
    return [(v, n) for v, n in (line.split() for line in p.read_text().splitlines())]


def aggregate(rows):
    return digest("".join(f"{v}  {k}\n" for k, v in sorted(rows.items())).encode())


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repo", required=True, type=Path)
    p.add_argument("--lean", required=True, type=Path)
    p.add_argument("--library-root", required=True, type=Path)
    p.add_argument("--output", type=Path)
    p.add_argument("--verify-only", action="store_true")
    a = p.parse_args()
    for v, n in read_rows(P/"SHA256SUMS"):
        assert h((P/n).resolve()) == v, n
    lock = json.loads((P/"ANCESTOR-LOCK.json").read_text())
    assert h(a.lean) == lock["lean_executable_sha256"]
    assert h(P/"PUBLIC-SOURCE-ORDER") == lock["public_source_order_sha256"]
    for k,v in lock["stock"].items():
        assert h(a.library_root/"mathlib/.lake/build/lib/lean/Mathlib"/k) == v, k
    def blob(path):
        return subprocess.check_output(["git", "-C", str(a.repo), "show",
                                        f"{lock['public_parent']}:{path}"])
    parents = [(Path(n).name, blob(n)) for v,n in read_rows(P/"PUBLIC-SOURCE-ORDER")]
    for (_, data), (v, _) in zip(parents, read_rows(P/"PUBLIC-SOURCE-ORDER")):
        assert digest(data) == v
    assert [n for n,_ in parents] == ["IntegerPolyRootReplay.lean", "IntegerPolyPacking.lean"]
    leaves = []
    for v,n in read_rows(P/"COMPILE-ORDER"):
        f = (P/n).resolve()
        assert f.parent in {P/"lean", (P/"../../lean"/REL).resolve()} and h(f) == v
        leaves.append(f)
    assert [f.name for f in leaves] == ["IntegerPackedPrefix.lean", "IntegerPackedPrefixAudit.lean"]
    expected = {n:v for v,n in read_rows(P/"REBUILT-ARTIFACTS")}
    assert len(expected) == lock["result_object_files"] and aggregate(expected) == lock["result_object_sha256"]
    parent_stems = [Path(n).stem for n,_ in parents]
    ancestor = {k:v for k,v in expected.items() if any(k.startswith(str(REL/s)+".") for s in parent_stems)}
    assert len(ancestor) == lock["ancestor_object_files"] and aggregate(ancestor) == lock["ancestor_object_sha256"]
    engine_src = blob(lock["engine_path"])
    assert digest(engine_src) == lock["engine_sha256"]
    print("PASS exact public source parents, two new sources, stock and artifact pins", flush=True)
    if a.verify_only:
        assert a.output is None
        return
    assert a.output is not None and not a.output.exists()
    libs = sorted(a.library_root.resolve().glob("*/.lake/build/lib/lean"))
    assert len(libs) >= 8
    env = {"__name__": "_pinned_replay_engine", "__file__": __file__}
    exec(compile(engine_src, lock["engine_path"], "exec"), env)
    def report(*x, **kw):
        if x != ("PASS: four fresh modules and both exact standard-only audits",):
            print(*x, **kw)
    env["print"] = report
    with tempfile.TemporaryDirectory(prefix="signed-prefix-sources-") as t:
        root = Path(t)
        paths = []
        for name,data in parents:
            f=root/name
            f.write_bytes(data)
            paths.append(f)
        env["build"](a.lean.resolve(), a.output.resolve(), libs, {}, paths+leaves)
    for k,v in expected.items():
        assert h(a.output/k) == v, k
    assert (a.output/"IntegerPackedPrefixAudit.log").read_bytes() == (P/"AXIOMS.out").read_bytes()
    print("PASS four fresh modules, exact20 objects, two-name audit with only propext and Quot.sound")


if __name__ == "__main__":
    main()
