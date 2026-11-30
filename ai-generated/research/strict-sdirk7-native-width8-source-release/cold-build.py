#!/usr/bin/env python3
"""Verify the source release and optionally build its reachable original source graph.

By design this never reads a previous object directory or copies sources into
an integration checkout. Supply the pinned Mathlib and package roots via Lake.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

IMPORT = re.compile(r"(?:(?:public|private|meta|all)[ \t]+)*import[ \t]+([\w.]+)")
EXTERNAL = {
    "Init", "Lean", "Std", "Mathlib", "Aesop", "Batteries", "Qq", "Plausible",
    "LeanSearchClient", "ProofWidgets", "ImportGraph",
}


def imports(path: Path):
    """Read only the Lean header, skipping nested documentation and line comments."""
    t = path.read_text()
    i = 0
    while i < len(t):
        if t[i].isspace():
            i += 1
        elif t.startswith("--", i):
            j = t.find("\n", i)
            i = len(t) if j < 0 else j + 1
        elif t.startswith("/-", i):
            level = 1
            i += 2
            while level and i < len(t):
                if t.startswith("/-", i):
                    level += 1
                    i += 2
                elif t.startswith("-/", i):
                    level -= 1
                    i += 2
                else:
                    i += 1
            if level:
                raise ValueError(f"unterminated Lean comment in {path}")
        else:
            j = t.find("\n", i)
            j = len(t) if j < 0 else j
            line = t[i:j].split("--", 1)[0].strip()
            if line not in ("module", "prelude"):
                m = IMPORT.fullmatch(line)
                if m is None:
                    break
                yield m.group(1)
            i = j + 1


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def manifest(root: Path, expected: str) -> list[Path]:
    f = root / "manifest.sha256"
    if digest(f) != expected:
        raise ValueError(f"manifest mismatch: {f}")
    files = []
    for line in f.read_text().splitlines():
        value, name = line.split(maxsplit=1)
        name = name.removeprefix("*")
        item = root / name
        if not item.resolve().is_relative_to(root.resolve()) or item.is_symlink():
            raise ValueError(f"manifest member escapes its packet: {item}")
        if digest(item) != value:
            raise ValueError(f"source checksum mismatch: {item}")
        files.append(item)
    return files


def order(release, repo: Path, stage: Path):
    db: dict[str, tuple[int, Path, Path]] = {}

    def add(module: str, group: int, root: Path, path: Path):
        if module in db:
            raise ValueError(f"duplicate module {module}: {db[module][2]}, {path}")
        db[module] = group, root, path

    def main_files(root: Path, prefix: Path):
        for f in sorted(prefix.rglob("*.lean")):
            if any(x.startswith(".") for x in f.relative_to(root).parts):
                continue
            name = ".".join(f.relative_to(root).with_suffix("").parts)
            add(name, -1, root, f)

    cert = repo / "ai-generated/lean"
    main_files(cert, cert / "RKCert")
    add("RKCert", -1, cert, cert / "RKCert.lean")
    main_files(repo, repo / "RKResearch")
    add("RKResearch", -1, repo, repo / "RKResearch.lean")

    for item in release["baseline"]["published_packets"]:
        root = repo / item["path"]
        for f in manifest(root, item["manifest_sha256"]):
            if f.suffix == ".lean":
                add(f.stem, -1, root, f)

    assert len(release["packages"]) == release["package_count"] == 36
    for i, item in enumerate(release["packages"]):
        root = stage / item["directory"]
        count = 0
        for f in manifest(root, item["manifest_sha256"]):
            if f.suffix == ".lean":
                add(f.stem, i, root, f)
                count += 1
        if count != item["lean_sources"]:
            raise ValueError(f"manifested Lean source count changed: {root}")
    for item in release["independent_arithmetic"]:
        manifest(stage / item["directory"], item["manifest_sha256"])

    # Validate across every packaged source, even beyond the requested endpoint.
    for module, (group, _, path) in db.items():
        if group < 0:
            continue
        for dep in imports(path):
            if dep in db and db[dep][0] > group:
                raise ValueError(f"package order reversed at {module} -> {dep}")
            if dep not in db and dep.split(".")[0] not in EXTERNAL:
                raise ValueError(f"missing manifested import {module} -> {dep}")

    found, visiting, graph = set(), set(), []

    def visit(module: str):
        if module in found:
            return
        if module in visiting:
            raise ValueError(f"import cycle at {module}")
        if module not in db:
            if module.split(".")[0] not in EXTERNAL:
                raise ValueError(f"missing imported module {module}")
            return
        visiting.add(module)
        rec = db[module]
        for name in imports(rec[2]):
            visit(name)
        visiting.remove(module)
        found.add(module)
        graph.append((module, *rec))

    for module in release["entries"]:
        visit(module)
    for i, item in enumerate(release["packages"]):
        n = sum(g == i for _, g, _, _ in graph)
        if n != item["reachable_sources"]:
            raise ValueError(f"reachable closure changed for {item['directory']}: {n}")
    return graph


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--repo", required=True, type=Path)
    ap.add_argument("--stage", type=Path, help="staged manifest-listed research directories")
    ap.add_argument("--release", type=Path, default=Path(__file__).with_name("release.json"))
    ap.add_argument("--out", type=Path, help="fresh and empty object output, required for --build")
    ap.add_argument("--build", action="store_true")
    ap.add_argument("--show-plan", action="store_true")
    ap.add_argument("--lean", default="lean")
    ap.add_argument("--timeout", type=int, default=600)
    ap.add_argument("--max-mem", type=int, default=4500)
    c = ap.parse_args()
    repo = c.repo.resolve()
    stage = c.stage.resolve() if c.stage is not None else repo / "ai-generated/research"
    plan = json.loads(c.release.read_text())
    subprocess.run(["git", "merge-base", "--is-ancestor", plan["baseline"]["commit"], "HEAD"],
                   cwd=repo, check=True)
    graph = order(plan, repo, stage)
    new = sum(i >= 0 for _, i, _, _ in graph)
    print(f"Verified 36 research source packages; {new} reachable research modules and "
          f"{len(graph)-new} published dependencies.", flush=True)
    if c.show_plan:
        for module, group, _, path in graph:
            print(f"{module}\t{group}\t{path}")
    if not c.build:
        return
    if c.out is None:
        ap.error("--build needs --out")
    out = c.out.resolve()
    if out.exists() and any(out.iterdir()):
        ap.error("--out must be empty for a cold replay")
    out.mkdir(parents=True, exist_ok=True)
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(filter(None, (str(out), env.get("LEAN_PATH"))))
    env["LEAN_NUM_THREADS"] = "1"
    version = subprocess.check_output([c.lean, "--version"], text=True, cwd=repo, env=env)
    if plan["baseline"]["lean_commit"] not in version:
        raise ValueError(f"wrong pinned Lean: {version.strip()}")
    print(version.strip(), flush=True)
    for num, (module, _, root, path) in enumerate(graph, 1):
        dst = out.joinpath(*module.split(".")).with_suffix(".olean")
        dst.parent.mkdir(parents=True, exist_ok=True)
        print(f"[{num}/{len(graph)}] {module}", flush=True)
        subprocess.run([c.lean, "-j1", f"-M{c.max_mem}", "-o", str(dst),
                        str(path.relative_to(root))], cwd=root, env=env, check=True,
                       timeout=c.timeout)


if __name__ == "__main__":
    main()
