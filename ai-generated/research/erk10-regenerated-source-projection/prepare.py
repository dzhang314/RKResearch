#!/usr/bin/env python3
"""Assemble and verify the immutable ERK10 v4.36 source projection.

Python 3.11+ and Git 2.45+. All inputs are local; no Git fetch or checkout
writes. An optional cache seed is independently checked against Git.
"""

from argparse import ArgumentParser
from collections import deque
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha1, sha256
import json
import os
from pathlib import Path, PurePosixPath
import posixpath
import re
from shutil import copytree
from subprocess import check_output
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import perf_counter
import tomllib


PIN = "36ad56189fda821fb0972ff0d20b4e52755d668b"
M = "ai-generated/research/erk10-sixteen-rational-mirror"
P = "ai-generated/research/erk10-sixteen-rational-portfolio"
PKG = "ai-generated/lean"
N = f"{PKG}/RKCert/ReviewedNative"
BASE = "ERK10RationalSixteen"
HAND = {BASE + suffix for suffix in ("", "Core", "JoinPoint", "Next")}
TOP = "RKCert.ReviewedNative.ERK10DimensionZeroPortfolio"
GLUE = "RKCert.ReviewedNative.ERK10MirrorPortfolio"
CHARTS = (
    (BASE, "", f"{M}/native-sha256.txt", f"{M}/tableau.json"),
    ("ERK10MirrorCompact", "compact", f"{P}/compact-native-sha256.txt", f"{P}/theta-five-fourths.json"),
    ("ERK10MirrorThetaFour", "theta-four", f"{P}/theta-four-native-sha256.txt", f"{P}/theta-four.json"),
    ("ERK10MirrorUnit13", "unit13", f"{P}/unit13-native-sha256.txt", f"{P}/denominator-unit-at-13.json"),
)
SOURCE_PINS = {
    f"{M}/native-sha256.txt": "c9780bb7cb4030f5797017fd6e734302e45b16dbaf0e0868365ab5cd7b11a3ab",
    f"{P}/sources.sha256": "91d571db6cb0fedf6d8346398d8ad211561b1f96840d99b7c666d68f78e05fe3",
}
CANONICAL = {
    "profiles": "30d75af52fe3cd3066023c7d507732977fc4ec5bf1cf0119ba8d3b94b49f438a",
    "generated": "e62ab1ee825d52ba6112aed38c5d11cce35ca42a69a7753386a617faf7aac0dd",
    "all_native": "d44a0cc8a3e8c12133184979c059181fd2b20cc6fee4fe6ba61a2e23b49057fc",
}
ASSEMBLED_SHA = "954dc0368925c5e18218168c1b4d7548bbe416c257eebeee5860e840882669ea"
LOCK = "leanprover/lean4:v4.36.0"
MATHLIB = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
ROOT_META = ("lake-manifest.json", "lakefile.lean", "lean-toolchain", "RKResearch.lean", "LICENSE")
INNER_META = tuple(f"{PKG}/{leaf}" for leaf in ("lake-manifest.json", "lakefile.toml", "lean-toolchain", "RKCert.lean"))
IMPORT = re.compile(r"(?:public\s+|meta\s+)*import(?:\s+all)?\s+([A-Za-z_][A-Za-z0-9_'.]*)")
CANDIDATES = {
    "Mathlib": "mathlib", "Init": "lean", "Std": "lean", "Lean": "lean", "Lake": "lean",
    "Batteries": "batteries", "Aesop": "aesop", "Qq": "Qq", "ProofWidgets": "proofwidgets",
}


def require(ok, reason):
    if not ok:
        raise RuntimeError(reason)


def digest(data):
    return sha256(data).hexdigest()


def oid(data):
    return sha1(f"blob {len(data)}\x00".encode() + data).hexdigest()


def write_once(out, path, data):
    f = out / path
    f.parent.mkdir(parents=True, exist_ok=True)
    with f.open("xb") as stream:
        stream.write(data)


def normalized(path):
    return posixpath.normpath(path)


def split_manifest(data, where):
    out = {}
    for line in data.decode("utf-8").splitlines():
        parts = line.split("  ")
        require(len(parts) == 2 and re.fullmatch("[a-f0-9]{64}", parts[0]), f"bad manifest line in {where}")
        h, file = parts
        require(not PurePosixPath(file).is_absolute() and "\\" not in file, f"bad name {file}")
        path = normalized(posixpath.join(posixpath.dirname(where), file))
        require(path.startswith("ai-generated/") and path not in out, f"duplicate/outside path {file}")
        out[path] = h
    return out


class Inputs:
    def __init__(self, repo, cache, seed):
        self.repo = repo
        self.out = cache
        self.seed = seed
        self.read = {}
        self.how = {}
        self.tree = {}
        expect = self.git("rev-parse", "--verify", f"{PIN}^{{commit}}")
        require(expect.decode().strip() == PIN, "base revision is unavailable")
        for record in self.git("ls-tree", "-r", "-z", PIN).split(b"\0"):
            if not record:
                continue
            fields, file = record.split(b"\t", 1)
            mode, kind, git_oid = fields.decode().split()
            require(kind == "blob", f"non-blob entry {file!r}")
            self.tree[file.decode()] = (mode, git_oid)

    def git(self, *args):
        env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
        env.update(GIT_OPTIONAL_LOCKS="0", GIT_NO_LAZY_FETCH="1")
        return subprocess.check_output(("git", "--no-lazy-fetch", "-C", str(self.repo), *args), env=env)

    def get(self, path):
        require(path in self.tree and path == normalized(path) and not path.startswith("/"), f"untracked {path}")
        if path in self.read:
            return self.read[path]
        mode, expected = self.tree[path]
        require(mode in ("100644", "100755"), f"non-regular {path}")
        branch = self.seed / path if self.seed else None
        if branch and branch.is_file():
            require(branch.resolve().is_relative_to(self.seed), f"seed path escapes: {path}")
            content = branch.read_bytes()
            how = "seed"
        else:
            try:
                content = self.git("cat-file", "blob", expected)
            except subprocess.CalledProcessError:
                raise RuntimeError(f"missing local Git blob for {path}; use a complete clone or a pinned local seed") from None
            how = "git"
        require(oid(content) == expected, f"pinned Git blob mismatch {path}")
        write_once(self.out, path, content)
        self.read[path] = content
        self.how[path] = how
        return content

    def preload(self, paths):
        with ThreadPoolExecutor(max_workers=5) as threads:
            list(threads.map(self.get, sorted(set(paths))))


def header(blob):
    """Recognize the import syntax of these pinned files, not arbitrary Lean syntax."""
    depth, decl, found = 0, False, []
    # All these headers end well before 64 KiB, including on the large tables.
    for ln in blob[:65536].decode("utf-8", errors="ignore").splitlines():
        b, i = "", 0
        while i < len(ln):
            if ln.startswith("/-", i):
                depth += 1
                i += 2
            elif depth and ln.startswith("-/", i):
                depth -= 1
                i += 2
            elif not depth and ln.startswith("--", i):
                break
            else:
                if not depth:
                    b += ln[i]
                i += 1
        b = b.strip()
        if not b:
            continue
        if b == "module":
            require(not decl and not found, "late module")
            decl = True
        elif b == "prelude":
            pass
        elif m := IMPORT.fullmatch(b):
            found.append(m[1])
        else:
            require(not IMPORT.match(b) and not re.match(r"^(?:(?:public|meta)\s+)*import\b", b), "unrecognized Lean import")
            return decl, found
    return decl, found


def module_path(name):
    parts = name.split(".")
    candidate = "/".join(parts) + ".lean"
    if parts[0] == "RKCert":
        return f"{PKG}/{candidate}"
    if parts[0] == "RKResearch":
        return candidate
    return None


def names(data):
    out = data.decode("utf-8").splitlines()
    require(len(set(out)) == len(out) and all(re.fullmatch(f"{BASE}[A-Za-z0-9]*", n) for n in out), "bad module list")
    return set(out)


def check_bucket(paths, key, pins):
    msg = "".join(f"{pins[p]}  {posixpath.basename(p)}\n" for p in sorted(paths, key=posixpath.basename))
    require(len({posixpath.basename(p) for p in paths}) == len(paths), "duplicate native basename")
    require(digest(msg.encode()) == CANONICAL[key], f"inexact {key} allowlist")


def verify_locks(inputs):
    for prefix in ("", f"{PKG}/"):
        require(inputs.get(prefix + "lean-toolchain").decode().strip() == LOCK, "Lean lock changed")
    root = json.loads(inputs.get("lake-manifest.json"))
    inner = json.loads(inputs.get(f"{PKG}/lake-manifest.json"))
    packages = lambda lock: {p["name"]: p["rev"] for p in lock["packages"] if p["type"] == "git"}
    require(packages(root) == packages(inner) and packages(root)["mathlib"] == MATHLIB, "dependency pin disagreement")
    path_deps = [r for r in inner["packages"] if r["type"] == "path"]
    require(len(path_deps) == 1 and path_deps[0]["name"] == "RKResearch"
            and path_deps[0]["dir"] == "../.." and path_deps[0]["copy"] is False,
            "RKResearch path dependency changed")
    config = tomllib.loads(inputs.get(f"{PKG}/lakefile.toml").decode("utf-8"))
    require(config["name"] == "rk_certificates" and config["lean_lib"] == [{"name": "RKCert"}]
            and config["require"] == [{"name": "RKResearch", "path": "../.."}],
            "certificate layout changed")
    require(normalized(f"{PKG}/{config['require'][0]['path']}") == ".", "wrong relative package location")
    return packages(root)


def make(out, reader):
    started = perf_counter()
    reader.preload((*ROOT_META, *INNER_META, *SOURCE_PINS))
    packs = verify_locks(reader)
    for p, h in SOURCE_PINS.items():
        require(digest(reader.get(p)) == h, f"source manifest changed: {p}")
    m0 = split_manifest(reader.get(f"{M}/native-sha256.txt"), f"{M}/native-sha256.txt")
    p0 = split_manifest(reader.get(f"{P}/sources.sha256"), f"{P}/sources.sha256")
    require(len(m0) == 122 and len(p0) == 19, "source-pin list count")
    reader.preload(set(p0) | {p for p in m0 if not p.startswith(N + "/")} | {f"{N}/{n}.lean" for n in HAND})
    for p in (set(p0) | {p for p in m0 if p in reader.read}):
        require(oid(reader.get(p)) == reader.tree[p][1] and digest(reader.get(p)) == (p0 | m0)[p],
                f"source pin disagreement: {p}")
    native = names(reader.get(f"{M}/native-modules.txt"))
    shards = names(reader.get(f"{M}/generated-modules.txt"))
    require(len(native) == 115 and len(shards) == 110 and BASE + "JoinPoint" in shards, "unexpected initial module lists")
    arithmetic = (shards - {BASE + "JoinPoint"}) | {BASE + "Data", BASE + "Checks"}
    require(len(arithmetic) == 111 and arithmetic.isdisjoint(HAND) and arithmetic | HAND == native,
            "arithmetic allowlist disagreement")
    pins, genpaths, apaths, per_chart = {}, set(), set(), {}
    for prefix, variant, mf, source in CHARTS:
        require(source in set(m0) | set(p0), "unmanifested literal")
        pin = split_manifest(reader.get(mf), mf)
        npaths = {f"{N}/{prefix}{n[len(BASE):]}.lean" for n in native}
        aps = {f"{N}/{prefix}{n[len(BASE):]}.lean" for n in arithmetic}
        require(npaths == {p for p in pin if p.startswith(N + "/")} and len(npaths) == 115, f"{prefix}: native paths")
        expected_out = npaths if variant else aps
        require(genpaths.isdisjoint(expected_out) and pins.keys().isdisjoint(npaths), f"{prefix}: name collision")
        pins.update({p: pin[p] for p in npaths})
        genpaths |= expected_out
        apaths |= aps
        per_chart[prefix] = (expected_out, source)
    require((len(apaths), len(genpaths), len(pins)) == (444, 456, 460), "native counts")
    for label, bag in (("profiles", apaths), ("generated", genpaths), ("all_native", set(pins))):
        check_bucket(bag, label, pins)
    print(f"Source pins and strict native manifest verified in {perf_counter()-started:.3f}s", flush=True)
    genroot = out / "generated"
    generated = {}
    gen_started = perf_counter()
    with TemporaryDirectory(prefix="render-", dir=out) as testroot:
        staging = Path(testroot)
        for prefix, variant, _mf, _source in CHARTS:
            expected_out, source = per_chart[prefix]
            block = staging / prefix
            block.mkdir()
            env = [sys.executable, "-I", "-B", "-S"]
            if variant:
                task = env + [str(reader.out / P / "generate_native.py"), variant, str(block)]
            else:
                behavior = staging / "generated-modules.txt"
                task = env + [str(reader.out / M / "generate_lean.py"), "--source", str(reader.out / source),
                              "--emit", str(block), "--modules", str(behavior)]
            gen_env = dict(os.environ, TMPDIR=str(staging), TEMP=str(staging), TMP=str(staging))
            r = subprocess.run(task, cwd=staging, env=gen_env, check=True, capture_output=True)
            if not variant:
                require(behavior.read_bytes() == reader.get(f"{M}/generated-modules.txt"), "changed generated module receipt")
            require({f.name for f in block.iterdir()} == {posixpath.basename(p) for p in expected_out}, f"{prefix}: unwanted output")
            for path in sorted(expected_out):
                data = (block / posixpath.basename(path)).read_bytes()
                require(digest(data) == pins[path] and oid(data) == reader.tree[path][1], f"{path}: byte parity")
                require(header(data)[0], f"{path}: no module declaration")
                generated[path] = data
                # For the layer, use paths relative to the current Lake srcDir.
                write_once(genroot, path.removeprefix(PKG + "/"), data)
            print(prefix, len(expected_out), sum(len(generated[p]) for p in expected_out), r.stdout.decode().splitlines()[-1], flush=True)
    seconds = perf_counter() - gen_started
    require(len(generated) == 456 and sum(map(len, generated.values())) == 27_729_804, "unexpected rendered byte count")

    # Preserve the two-entrypoint package layout, and resolve all local
    # imports recursively from the tested endpoint. Umbrellas are copied
    # for provenance but are NOT entrypoints of the projected build.
    graph, external = {}, set()
    todo = deque([TOP])
    while todo:
        name = todo.popleft()
        p = module_path(name)
        if p is None:
            parent = name.split(".")[0]
            require(parent in CANDIDATES and (CANDIDATES[parent] == "lean" or CANDIDATES[parent] in packs),
                    f"unrecognized external import {name}")
            external.add(name)
        elif name not in graph:
            require(p in reader.tree, f"pinned local import missing: {name}")
            b = generated.get(p)
            if b is None:
                b = reader.get(p)
            mod, imports = header(b)
            require(mod, f"{p}: missing module declaration")
            graph[name] = imports
            todo.extend(imports)
    require({module_path(x) for x in graph}.issuperset(genpaths), "a generated module is not reached")
    require(set(generated).isdisjoint(reader.read), "generated/retained layer collision")
    ancestors = {}
    def depth(name, visited):
        require(name not in visited, f"local import cycle at {name}")
        if name in ancestors:
            return ancestors[name]
        if name not in graph:
            return 0
        d = 1 + max((depth(n, visited | {name}) for n in graph[name]), default=0)
        ancestors[name] = d
        return d
    max_depth = depth(TOP, set())
    require(set(ancestors) == graph.keys(), "local endpoints not reached")

    view = out / "build-root"
    copytree(reader.out, view)
    for p in sorted(genpaths):
        require(not (view / p).exists(), f"source overlay collision: {p}")
        write_once(view, p, (genroot / p.removeprefix(PKG + "/")).read_bytes())

    for manifest in (f"{M}/native-sha256.txt", f"{P}/sources.sha256", *(m for _, v, m, _ in CHARTS if v)):
        checks = split_manifest((view / manifest).read_bytes(), manifest)
        for p, h in checks.items():
            require(digest((view / p).read_bytes()) == h, f"build-root replay mismatch {p}")
        print("Replayed", manifest, len(checks), "entries", flush=True)
    for name, imps in graph.items():
        p = module_path(name)
        b = (view / p).read_bytes()
        require(oid(b) == reader.tree[p][1] and header(b) == (True, imps), f"build-root import mismatch {name}")
    roots = [view / p for p in ROOT_META + INNER_META]
    require(all(p.is_file() for p in roots), "build config disappeared")

    api = {}
    for name in (TOP, GLUE):
        b = (view / module_path(name)).read_text()
        ns = re.search(r"(?m)^namespace\s+(\S+)", b)
        require(ns is not None and "." in ns[1], f"{name}: no namespace")
        queries = re.findall(r"(?m)^#print axioms\s+(\S+)", b)
        api[name] = [q if q.startswith("RKResearch.") else f"{ns[1]}.{q}" for q in queries]
        require(api[name], f"{name}: missing axiom queries")
    audit = f"module\n\nimport {TOP}\n\n" + "\n".join(f"#print axioms {name}" for n in api for name in api[n]) + "\n"
    write_once(view, f"{PKG}/AuditGeneratedOverlay.lean", audit.encode())
    for entry in view.rglob("*"):
        require(not entry.is_symlink() and entry.name != ".lake" and ".olean" not in entry.name,
                f"unexpected build-cache evidence {entry}")
        if entry.is_file():
            require(entry.stat().st_nlink == 1, f"non-independent source file {entry}")
    require((view / PKG / "../..").resolve() == view.resolve(), "Lake local dependency escapes")
    require(not (view / "ai-generated/palomar").exists(), "publication tree not requested")
    require(not tuple((view / "ai-generated").glob("release-compatibility*")), "release tree not requested")
    whole = source_inventory(out)
    require(digest(whole) == ASSEMBLED_SHA, "assembled source differs from the verified projection")
    write_once(out, "SOURCE-SHA256SUMS", whole)
    stats = {
        "status": "source preflight only, no Lean verification",
        "pinned_revision": PIN, "toolchain": LOCK, "locked_git_dependencies": packs,
        "native_target": TOP, "local_module_count": len(graph), "generated_module_count": len(genpaths),
        "generated_byte_count": sum(map(len, generated.values())), "native_module_count": len(pins),
        "explicit_external_import_count": len(external), "longest_local_chain": max_depth,
        "local_import_edges": sum(sum(x in graph for x in imps) for imps in graph.values()),
        "clean_source_projection": True, "preexisting_oleans_or_lake_dirs": 0, "source_symlinks_or_hardlinks": 0,
        "retained_inputs": {"n": len(reader.read), "fetch_channels": {k: sum(v == k for v in reader.how.values())
                                                                     for k in sorted(set(reader.how.values()))}},
        "profile_manifest_digests": CANONICAL, "public_axiom_queries": api,
        "generation_seconds_with_disk_and_index_checks": round(seconds, 6),
        "full_preflight_seconds": round(perf_counter() - started, 6),
    }
    write_once(out, "summary.json", (json.dumps(stats, indent=2) + "\n").encode())
    write_once(out, "import-closure.json", (json.dumps({"local": graph, "external": sorted(external)}, indent=2) + "\n").encode())
    write_once(out, "retained.git.tsv", "".join(f"{reader.tree[p][1]}\t{p}\n" for p in sorted(reader.read)).encode())
    write_once(out, "generated.sources.sha256",
               "".join(f"{pins[p]}  {p.removeprefix(PKG+'/')}\n" for p in sorted(genpaths)).encode())
    print(json.dumps(stats, indent=2))



def source_inventory(out):
    """Name and hash only assembled source files, never Lake build caches."""
    view = out / "build-root"
    require(view.is_dir() and not view.is_symlink(), "missing independent build-root")
    entries = []
    for here, dirs, files in os.walk(view):
        dirs[:] = sorted(n for n in dirs if n != ".lake")
        where = Path(here)
        require(all(not (where / n).is_symlink() for n in dirs), "unexpected source directory symlink")
        for name in files:
            p = where / name
            require(not p.is_symlink() and p.is_file(), f"non-regular source: {name}")
            rel = p.relative_to(view).as_posix()
            require("\n" not in rel, "unexpected new line in source name")
            entries.append((rel, digest(p.read_bytes())))
    require(len(entries) == 505, "source path count changed")
    return "".join(f"{h}  {p}\n" for p, h in sorted(entries)).encode()


def verify_projection(out):
    p = out / "SOURCE-SHA256SUMS"
    require(p.is_file() and not p.is_symlink(), "missing assembled source lock")
    want = p.read_bytes()
    require(digest(want) == ASSEMBLED_SHA and source_inventory(out) == want, "assembled source lock mismatch")
    print("505 assembled source files match the v4.36 source pin.")


def stage_packages(out, fixture):
    """Copy exactly the pinned external dependency roots into new scratch."""
    target = out / "build-root" / PKG / ".lake" / "packages"
    require(not target.parent.exists(), "workspace is not fresh")
    raw = json.loads((out / "build-root" / PKG / "lake-manifest.json").read_bytes())
    deps = {p["name"]: p["rev"] for p in raw["packages"] if p["type"] == "git"}
    require({p.name for p in fixture.iterdir()} == deps.keys(), "external fixture package set differs from the lock")
    git_env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
    git_env.update(GIT_OPTIONAL_LOCKS="0", GIT_NO_LAZY_FETCH="1")
    for name, rev in sorted(deps.items()):
        source = fixture / name
        require(source.is_dir() and not source.is_symlink(), f"non-independent package {name}")
        require((source / ".git").is_dir() and not (source / ".git").is_symlink()
                and not (source / ".git/objects/info/alternates").exists(), f"non-self-contained Git data for {name}")
        g = ("git", "--no-lazy-fetch", "-C", str(source))
        require(check_output((*g, "rev-parse", "HEAD"), env=git_env).decode().strip() == rev, f"unlocked package {name}")
        require(not check_output((*g, "status", "--porcelain", "--untracked-files=no"), env=git_env),
                f"tracked changes in package {name}")
        for p in source.rglob("*"):
            if p.is_symlink():
                require(not Path(os.readlink(p)).is_absolute() and p.resolve().is_relative_to(source.resolve()),
                        f"unsafe dependency symlink: {p.name}")
            if ".olean" in p.name:
                require(not any(x.startswith(("RKResearch", "RKCert")) for x in p.relative_to(source).parts),
                        "first-party olean in external fixture")
    graph = json.loads((out / "import-closure.json").read_text())
    base = fixture / "mathlib/.lake/build/lib/lean"
    missing = [m for m in graph["external"] if not (base / Path(*m.split(".")).with_suffix(".olean")).is_file()]
    require(not missing, "missing directly imported Mathlib artifacts: " + ", ".join(missing))
    target.mkdir(parents=True)
    for name in sorted(deps):
        copytree(fixture / name, target / name, symlinks=True)
    print(f"Copied {len(deps)} exact external packages only; no first-party oleans or package configuration overrides.")


def main():
    cl = ArgumentParser(description=__doc__)
    cl.add_argument("--repo", type=Path, help="checkout containing the immutable base revision; never written")
    cl.add_argument("--out", type=Path, help="NEW scratch destination")
    cl.add_argument("--seed", type=Path, help="optional previously sealed source inputs for sparse clones")
    cl.add_argument("--packages", type=Path, help="optional exact cached external dependencies, copied read-only")
    cl.add_argument("--verify", type=Path, help="check an existing projection without writing anything")
    args = cl.parse_args()
    if args.verify is not None:
        require(all(x is None for x in (args.repo, args.out, args.seed, args.packages)), "--verify is read-only and exclusive")
        verify_projection(args.verify.resolve(strict=True))
        return
    require(args.repo is not None and args.out is not None, "assembly requires --repo and --out")
    src, out = args.repo.resolve(strict=True), args.out.resolve()
    def separate(x):
        require(not out.is_relative_to(x) and not x.is_relative_to(out), "output may not overlap an input directory")
    separate(src)
    if args.seed is not None:
        args.seed = args.seed.resolve(strict=True)
        separate(args.seed)
    if args.packages is not None:
        args.packages = args.packages.resolve(strict=True)
        separate(args.packages)
    out.mkdir()
    make(out, Inputs(src, out / "retained", args.seed))
    verify_projection(out)
    if args.packages is not None:
        stage_packages(out, args.packages)


if __name__ == "__main__":
    main()
