#!/usr/bin/env python3
"""Build a small native RK slice in an isolated project; never lake-update the checkout.

  python3 rk-verify-bootstrap.py 434 REPO SCRATCH --bin LEAN_INSTALL/bin
  python3 rk-verify-bootstrap.py 436 REPO SCRATCH --bin LEAN_INSTALL/bin

Use a dedicated SCRATCH outside REPO. Projects are SCRATCH/rk-verify-PIN/ai-generated/lean.
The default compiler bin is SCRATCH/rk-native-toolchains/lean-VERSION-linux/bin.
Re-running refreshes the Lean sources unless --keep-source is given. Use a fresh
scratch for release replays. Requires Python 3.9+, Git, curl and the pinned Lean.
"""
import argparse
import json
import os
import re
import shutil
import subprocess
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

PINS = {  # Lean version, Lean commit, Mathlib commit
    "434": ("4.34.1", "5045d0056413266e57c625dcd7c365b10e377c52", "d13f23b723b8a846827a245b89c10fc7d3f11612"),
    "436": ("4.36.0", "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9", "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"),
}
parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
parser.add_argument("pin", choices=PINS)
parser.add_argument("repo", type=Path)
parser.add_argument("scratch", type=Path)
parser.add_argument("--bin", type=Path, help="directory containing the pinned lean and lake")
parser.add_argument("--keep-source", action="store_true")
parser.add_argument("--extra", action="append", default=[], help="additional RKCert module (repeatable)")
args = parser.parse_args()
version, compiler, mathlib = PINS[args.pin]
repo, scratch = args.repo.resolve(), args.scratch.resolve()
project = (scratch / ("rk-verify-" + args.pin)).resolve()
work = project / "ai-generated/lean"
if repo.is_relative_to(project) or project.is_relative_to(repo) or not (repo / "lakefile.lean").is_file():
    parser.error("provide an RKResearch checkout and a separate scratch directory")
tools = (args.bin or scratch / f"rk-native-toolchains/lean-{version}-linux/bin").resolve()
if subprocess.check_output([tools / "lean", "--githash"], text=True).strip() != compiler:
    parser.error(f"expected Lean {version} at {compiler}")
os.environ["PATH"] = str(tools) + os.pathsep + os.environ["PATH"]
os.environ["MATHLIB_CACHE_DIR"] = str(work / ".lake/cache")
os.environ.setdefault("LEAN_NUM_THREADS", "3")

# The archived 4.34.1 lock predates the local RKResearch dependency.
manifest = "lake-manifest.json"
path = manifest if args.pin == "436" else f"ai-generated/release-compatibility/locks/v{version}/{manifest}"
raw = (repo / path).read_bytes() if (repo / path).exists() else subprocess.check_output(
    ["git", "show", "HEAD:" + path], cwd=repo)  # sparse checkout
lock = json.loads(raw)
packages = lock["packages"]
if not any(p["name"] == "mathlib" and p["rev"] == mathlib and p["inputRev"] == "v" + version for p in packages):
    parser.error("wrong Mathlib pin in " + path)
local = next(p for p in json.loads((repo / "ai-generated/lean" / manifest).read_text())["packages"]
             if p["name"] == "RKResearch" and p["type"] == "path" and p["dir"] == "../..")
if args.pin == "434":
    local.pop("copy", None)
work.mkdir(parents=True, exist_ok=True)
for root, name, deps in [(project, "RKResearch", packages),
                         (work, "rk_certificates", [local] + [dict(p, inherited=True) for p in packages])]:
    (root / manifest).write_text(json.dumps(dict(lock, name=name, packages=deps), indent=2) + "\n")
    (root / "lean-toolchain").write_text(f"leanprover/lean4:v{version}\n")
for rel in ("lakefile.lean", "RKResearch.lean", "RKResearch", "ai-generated/lean/lakefile.toml",
            "ai-generated/lean/RKCert.lean", "ai-generated/lean/RKCert"):
    if args.keep_source and (project / rel).exists():
        continue
    if (repo / rel).is_dir():
        shutil.copytree(repo / rel, project / rel, dirs_exist_ok=True)
    else:
        shutil.copy2(repo / rel, project / rel)

def fetch(p):
    dest = work / ".lake/packages" / p["name"]
    dest.mkdir(parents=True, exist_ok=True)

    def git(*cmd):
        return subprocess.check_output(["git", *cmd], cwd=dest, text=True).strip()

    if not (dest / ".git").exists():
        git("init", "-q")
        git("remote", "add", "origin", p["url"])
    if git("remote", "get-url", "origin") != p["url"]:
        raise SystemExit(f"wrong origin: {dest}")
    if not (dest / ".git/shallow").exists():
        git("fetch", "-q", "--no-tags", "--depth=1", "origin", p["rev"])
        git("checkout", "--detach", "-q", p["rev"])
    if git("rev-parse", "HEAD") != p["rev"] or git("status", "--porcelain", "-uno"):
        raise SystemExit(f"dependency not clean at {p['rev']}: {dest}")

with ThreadPoolExecutor(max_workers=4) as pool:
    list(pool.map(fetch, packages))

targets = ["RKCert.ReviewedNative." + x for x in
           ("AugmentedPacketPivots", "UnitSpine", "ComplementaryMoments")] + args.extra
roots = {"Mathlib.RingTheory." + x for x in
         ("Nakayama", "LocalRing.MaximalIdeal.Basic", "Ideal.Colon", "Ideal.Quotient.Defs")}
seen = set()

def visit(name):
    if name in seen:
        return
    seen.add(name)
    if name == "Mathlib":
        raise SystemExit("refusing to download the full Mathlib cache")
    if name.startswith("Mathlib."):
        roots.add(name)
    elif name.startswith(("RKCert.", "RKResearch.")) or name == "RKResearch":
        root = work if name.startswith("RKCert.") else project
        source = root / (name.replace(".", "/") + ".lean")
        for child in re.findall(r"^(?:public )?(?:meta )?import (?:all )?(\S+)", source.read_text(), re.M):
            visit(child)

for target in targets:
    if not re.fullmatch(r"RKCert(?:\.\w+)+", target):
        parser.error("pass individual RKCert modules, not packages")
    visit(target)
print(f"Lean {version} {compiler}, Mathlib {mathlib}, {len(roots)} cache roots", flush=True)
subprocess.run([tools / "lake", "exe", "cache", "get", *sorted(roots)], cwd=work, check=True)
subprocess.run([tools / "lake", "build", *targets], cwd=work, check=True)
