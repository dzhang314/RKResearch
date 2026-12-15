#!/usr/bin/env python3
"""Replay a generated ERK packet and its axiom audit in an isolated overlay.

From a matching Lake project with the base imports built (Python 3.11+, Linux):
  lake env python3 -IB replay.py work/15/core erk15/Audit15.lean run15
Add --extra ai-generated/lean --extra . to recheck local imports from source.
For lower import RSS add --setup-base with the matching Lake-generated
.lake/build/ir/RKCert/ReviewedNative/AugmentedPacketPivots.setup.json.
Use --plan instead of a build to inspect the order; --first Checks9 can be
repeated for a custom risk-first order, always subject to dependencies.
Use --reuse OLD_RUN to reuse checked modules (never the final audit).
For pre-resume receipts, --legacy-unchanged-base attests the same untouched
Lake project/toolchain and the original runner's default options.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import time

RSS_KIB, SECONDS = 1_835_008, 70
LEAN_OPTIONS = ("-j1", "-DwarningAsError=true")
ART_EXTS = (".olean", ".olean.server", ".olean.private", ".ir.sig", ".ir")
IMPORT = re.compile(r"^[ \t]*(?:(?:public|meta)[ \t]+)*import[ \t]+(?:all[ \t]+)?"
                    r"(\w+(?:\.\w+)*)[ \t]*(?:--[^\n]*)?$", re.M)


def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def plan(args):
    """Read this generator's one-import-per-line Lean module headers."""
    sources, deps, hashes = {}, {}, {}
    audit = args.audit.stem
    generated = sorted(args.core.rglob("*.lean"))
    if not generated:
        raise SystemExit("empty core: pass the generated core/ directory")
    manifest = args.audit.with_name("GENERATED-SHA256SUMS")
    if manifest.exists():
        actual = "".join(f"{digest(f)}  core/{f.relative_to(args.core).as_posix()}\n"
                         for f in generated)
        if actual != manifest.read_text():
            raise SystemExit("generated file list or SHA-256 mismatch")

    def add(name, root, path):
        if name in sources:
            return
        sources[name] = root, path
        hashes[name] = digest(path)
        text = path.read_text(encoding="utf-8")
        if not text.startswith("module\n"):
            raise SystemExit(f"{name}: expected module header")
        deps[name] = set(IMPORT.findall(text))
        for dep in sorted(deps[name]):
            for parent in [args.core, *args.extra]:
                src = parent / Path(*dep.split(".")).with_suffix(".lean")
                if src.is_file():
                    add(dep, parent, src)
                    break

    for src in generated:
        add(".".join(src.relative_to(args.core).with_suffix("").parts), args.core, src)
    if audit in sources:
        raise SystemExit("audit module name collides with a replay module")
    add(audit, args.audit.parent, args.audit)
    deps[audit].update(sources.keys() - {audit})
    pending, order = set(sources), []
    preferred = []
    for suffix in args.first:
        match = [n for n in sources if n.endswith(suffix)]
        if len(match) != 1:
            raise SystemExit(f"non-unique or missing module suffix: {suffix}")
        if match[0] not in preferred:
            preferred.append(match[0])

    def risk(name):
        check = re.search(r"Checks(\d+)$", name)
        # Largest static providers first. At p=15 try the last grade, largest
        # proof source and large-integer band before the remaining checks.
        rank = 0
        if check:
            rank = {"9": 1, "7": 2, "3": 3}.get(check[1], 4) if "ERK15" in name else 4
        if name.endswith("Witness"):
            rank = 5
        return rank, -sources[name][1].stat().st_size, name

    while pending:
        ready = {n for n in pending if not deps[n] & pending}
        if not ready:
            raise SystemExit(f"cyclic dependencies: {sorted(pending)}")
        if preferred:
            needed = {preferred[0]}
            while not needed & ready:
                more = set().union(*(deps[n] for n in needed)) & pending - needed
                if not more:
                    raise SystemExit(f"cyclic dependencies: {sorted(needed)}")
                needed |= more
            ready &= needed
        name = min(ready, key=risk)
        pending.remove(name)
        if name in preferred:
            preferred.remove(name)
        order.append(name)
    return [(n, *sources[n], hashes[n], deps[n]) for n in order]


def overlay(lib, modules):
    # Lean resolves the *first package root*, not the first matching .olean.
    # Merge compiled siblings here, never an old artifact of a replay target.
    old = os.environ.get("LEAN_PATH", "")
    for pkg in {n.split(".")[0] for n in modules}:
        for entry in filter(None, old.split(os.pathsep)):
            root = Path(entry).resolve()
            if not (root / pkg).is_dir():
                continue
            for f in (root / pkg).rglob("*"):
                if not f.is_file() or not f.name.endswith(ART_EXTS):
                    continue
                rel = f.relative_to(root)
                if ".".join((*rel.parent.parts, f.name.split(".")[0])) in modules:
                    continue
                dest = lib / rel
                dest.parent.mkdir(parents=True, exist_ok=True)
                dest.symlink_to(f)
            break
    return dict(os.environ, LEAN_PATH=os.pathsep.join(filter(None, (str(lib), old))))


def mod_path(name):
    return Path(*name.split(".")).with_suffix(".olean")


def json_digest(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def artifact_files(root):
    return {f for f in root.rglob("*") if f.is_file() and f.name.endswith(ART_EXTS)}


def artifact_stat(path):
    st = path.stat()
    return st.st_dev, st.st_ino, st.st_size, st.st_mtime_ns, st.st_ctime_ns


def dependency_drift(snapshot, roots, before):
    changes = [("added", f) for f in set().union(*(artifact_files(p) for p in roots)) - before]
    for f, old in snapshot.items():
        try:
            now = artifact_stat(f)
        except (FileNotFoundError, NotADirectoryError):
            changes.append(("removed", f))
            continue
        if now != old:
            changes.append(("modified", f))

    def label(f):
        for i, root in enumerate(roots):
            if f.is_relative_to(root):
                return f"search[{i}]/{f.relative_to(root).as_posix()}"
        return f"explicit/{f.name}"

    return sorted((tag, label(f)) for tag, f in changes)


def dep_snapshot(lean, imports, needed):
    """Pin the setup's actual artifacts and all file-search fallbacks.

    The legacy timestamp gate checks the relevant dependency closure only:
    unrelated optional artifacts in the same Lake project may be added later.
    Later receipts snapshot whole fallback directories, conservatively.
    """
    tool = Path(lean).resolve()
    toolroot = Path(os.environ.get("LEAN_SYSROOT", tool.parent.parent)).resolve()
    builtins = toolroot / "lib" / "lean"
    paths = [Path(x).resolve() for x in filter(None, os.environ.get("LEAN_PATH", "").split(os.pathsep))]
    fallback, important = {}, {tool}
    for name in sorted(needed - imports.keys()):
        rel = mod_path(name)
        pkg = name.split(".")[0]
        for directory in [*paths, builtins]:
            if (directory / pkg).is_dir() or (directory / f"{pkg}.olean").is_file():
                f = directory / rel
                if not f.is_file():
                    raise SystemExit(f"missing prebuilt import {name}")
                fallback[name] = f
                important.update(q for q in f.parent.glob(f.stem + ".*")
                                 if q.is_file() and q.name.endswith(ART_EXTS))
                break
        else:
            raise SystemExit(f"unknown prebuilt import {name}")
    important.update(Path(p) for arts in imports.values() for row in arts for p in row)
    for directory in (builtins, toolroot / "lib"):
        if directory.is_dir():
            important.update(p for p in directory.glob("*.so*") if p.is_file())
    snapshot = {}
    roots = list(dict.fromkeys([*paths, builtins]))
    for p in roots:
        if p.is_dir():
            found = artifact_files(p)
            snapshot.update((f, None) for f in found)
            if p == builtins:
                important.update(found)
    before = set(snapshot)
    snapshot.update((f, None) for f in important)
    for f in snapshot:
        snapshot[f] = artifact_stat(f)
    runtime_env = {k: v for k, v in os.environ.items()
                   if k.startswith("LEAN_") or k in ("LD_PRELOAD", "LD_LIBRARY_PATH")}
    # No host paths are included in the receipt; they enter only this digest.
    key = json_digest([runtime_env, [(str(f), *snapshot[f]) for f in sorted(snapshot)],
                       [(str(f), digest(f)) for f in sorted(important - {f for f in important
                                                                       if f.is_relative_to(builtins)})]])
    return key, snapshot, important, fallback, roots, before


def old_checks(args, receipt, setup_fields, snapshot, important, fallback, modules):
    old = args.reuse
    rec_path = old / "REPLAY.json"
    prior = json.loads(rec_path.read_text())
    if prior.get("lean_binary_sha256") != receipt["lean_binary_sha256"]:
        raise SystemExit("cannot reuse: different Lean binary")
    if prior.get("setup_base_sha256") != receipt.get("setup_base_sha256"):
        raise SystemExit("cannot reuse: different Lake setup")
    previous = prior.get("resume_context")
    if previous is not None:
        if previous != receipt["resume_context"]:
            raise SystemExit("cannot reuse: build options or dependency snapshot changed")
    elif not args.legacy_unchanged_base:
        raise SystemExit("legacy receipt has no environment stamp; recheck or use --legacy-unchanged-base")
    else:
        if not args.setup_base or args.extra or args.max_bytes != 2_020_000:
            raise SystemExit("legacy reuse needs the same Lake setup, no --extra and default artifact guard")
        if not prior["checks"]:
            raise SystemExit("legacy receipt has no completed checks")
        first = prior["checks"][0]["module"]
        if not re.fullmatch(r"\w+(?:\.\w+)*", first):
            raise SystemExit("invalid legacy module name")
        stamp = (old / f"{first}.log").stat().st_mtime_ns
        if any(max(snapshot[f][3:]) > stamp for f in important):
            raise SystemExit("cannot reuse: a required base artifact changed after the legacy run started")
        for n, f in fallback.items():
            if n.split(".")[0] in {m.split(".")[0] for m in modules}:
                prev = old / "lib" / mod_path(n)
                if not prev.is_symlink() or prev.resolve() != f.resolve():
                    raise SystemExit(f"cannot reuse: {n} has a different base build")
    if args.setup_base:
        prior_setup = json.loads((old / "current.setup.json").read_text())
        if {k: v for k, v in prior_setup.items() if k != "name"} != setup_fields:
            raise SystemExit("cannot reuse: old resolved setup or options mismatch")
    checks = {c["module"]: c for c in prior["checks"]}
    if len(checks) != len(prior["checks"]):
        raise SystemExit("duplicate entries in previous receipt")
    receipt["parent_receipt_sha256"] = digest(rec_path)
    return checks


def cached(old, prior, name, sha, imports, reused, modules, cap):
    """Verify the old successful record and every byte before copying."""
    if prior is None or not imports & modules <= reused:
        return None
    if (prior.get("source_sha256") != sha or "failure" not in prior or prior["failure"] is not None or
            not 0 < prior.get("peak_rss_kib", 0) < RSS_KIB or not 0 <= prior.get("seconds", -1) < SECONDS or
            prior.get("local_imports", sorted(imports & modules)) != sorted(imports & modules)):
        return None
    log = old / f"{name}.log"
    dst = old / "lib" / mod_path(name)
    arts = prior.get("artifacts", {})
    if not log.is_file() or log.is_symlink() or not dst.is_file() or not arts.get(dst.name, {}).get("bytes"):
        return None
    output = log.read_bytes()
    if hashlib.sha256(output).hexdigest() != prior["output_sha256"] or b"sorryAx" in output:
        return None
    blobs = {}
    paths = list(dst.parent.glob(dst.stem + ".*"))
    if set(arts) != {f.name for f in paths}:
        return None
    for f in paths:
        if not f.name.endswith(ART_EXTS) or not f.is_file() or f.is_symlink() or f.stat().st_size > cap:
            return None
        data = f.read_bytes()
        if arts[f.name] != dict(bytes=len(data), sha256=hashlib.sha256(data).hexdigest()):
            return None
        blobs[f.name] = data
    return output, blobs


def low_space(work):
    for path, mib in [("/tmp", 768), (work, 1024)]:
        if shutil.disk_usage(path).free < mib * 2**20:
            return f"free space below {mib} MiB"


def watch(cmd, env, log):
    """Monitor live VmHWM; wait4 supplies this process's final peak in KiB."""
    start = time.monotonic()
    reason = None
    with log.open("wb") as out, subprocess.Popen(
            cmd, env=env, stdout=out, stderr=subprocess.STDOUT) as p:
        status = Path(f"/proc/{p.pid}/status")
        while True:
            pid, code, usage = os.wait4(p.pid, os.WNOHANG)
            if pid:
                p.returncode = os.waitstatus_to_exitcode(code)
                break
            try:
                hwm = re.search(r"VmHWM:\s+(\d+)", status.read_text())
                if hwm and int(hwm[1]) >= RSS_KIB:
                    reason = "RSS limit"
                elif time.monotonic() - start >= SECONDS:
                    reason = "wall time limit"
                else:
                    reason = low_space(log.parent)
                if reason:
                    os.kill(p.pid, signal.SIGKILL)
                    _, code, usage = os.wait4(p.pid, 0)
                    p.returncode = os.waitstatus_to_exitcode(code)
                    break
            except (FileNotFoundError, ProcessLookupError):
                pass
            time.sleep(.02)
    elapsed = time.monotonic() - start
    if usage.ru_maxrss >= RSS_KIB:
        reason = "RSS limit"
    elif elapsed >= SECONDS:
        reason = "wall time limit"
    elif p.returncode and not reason:
        reason = f"Lean exit {p.returncode}"
    return usage.ru_maxrss, round(elapsed, 3), reason


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("core", type=Path)
    parser.add_argument("audit", type=Path)
    parser.add_argument("run", type=Path, help="new directory for artifacts, logs and REPLAY.json")
    parser.add_argument("--extra", type=Path, action="append", default=[], help="extra import source root")
    parser.add_argument("--setup-base", type=Path, help="reuse Lake's external importArts, not its imports/options")
    parser.add_argument("--first", action="append", default=[], help="prioritize a module by unique suffix")
    parser.add_argument("--max-bytes", type=int, default=2_020_000, help="limit per generated artifact")
    parser.add_argument("--reuse", type=Path, help="verify and reuse successful checks from an old run")
    parser.add_argument("--legacy-unchanged-base", action="store_true",
                        help="attest unchanged Lake project, toolchain and default options for legacy reuse")
    parser.add_argument("--plan", action="store_true", help="show source hashes/order/reuse without running Lean")
    args = parser.parse_args()
    if args.legacy_unchanged_base and not args.reuse:
        parser.error("--legacy-unchanged-base requires --reuse")
    if args.max_bytes < 1:
        parser.error("artifact budget must be positive")
    steps = plan(args)
    if args.plan and not args.reuse:
        for name, _, src, sha, _ in steps:
            print(sha, src.stat().st_size, name)
        return
    lean = shutil.which("lean")
    if not lean or not Path("/proc/self/status").is_file():
        parser.error("use lake env on Linux")
    run = args.run.resolve()
    lib = run / "lib"
    modules = {s[0] for s in steps[:-1]}
    needed = set.union(*(s[-1] for s in steps)) - modules
    receipt = dict(complete=False, lean_binary_sha256=digest(Path(lean)), checks=[], reused_checks=0)
    imports = {}
    if args.setup_base:
        base = json.loads(args.setup_base.read_text())
        # The same external dependencies as the shared packet theorem. Never
        # override imports/options, or reuse an artifact of a replay target.
        imports = {n: a for n, a in base["importArts"].items() if n not in modules}
        receipt["setup_base_sha256"] = digest(args.setup_base)
    setup_fields = dict(isModule=True, importArts=imports, plugins=[], dynlibs=[], options={})
    snapshot_key, snapshot, important, fallback, roots, before = dep_snapshot(lean, imports, needed)
    receipt["resume_context"] = json_digest([snapshot_key, receipt.get("setup_base_sha256"),
                                             LEAN_OPTIONS, RSS_KIB, SECONDS, args.max_bytes])
    prior = old_checks(args, receipt, setup_fields, snapshot, important, fallback, modules) if args.reuse else {}
    reused = set()
    if not args.plan:
        run.mkdir(parents=True, exist_ok=False)
        env = overlay(lib, modules)
    for i, (name, root, source, sha, uses) in enumerate(steps, 1):
        audit = i == len(steps)
        found = None if audit or not args.reuse else cached(
            args.reuse, prior.get(name), name, sha, uses, reused, modules, args.max_bytes)
        if found is not None:
            reused.add(name)
        if args.plan:
            print(sha, "reuse" if found is not None else "build", name)
            continue
        if reason := low_space(run):
            raise SystemExit(reason)
        if digest(source) != sha:
            raise SystemExit(f"{name}: source changed during replay")
        log = run / f"{name}.log"
        dst = lib / mod_path(name)
        cmd = [lean, *LEAN_OPTIONS, "-R", root.resolve()]
        if args.setup_base:
            setup = run / "current.setup.json"
            setup.write_text(json.dumps(dict(name=name, **setup_fields)))
            cmd += ["--setup", setup]
        if not audit:
            dst.parent.mkdir(parents=True, exist_ok=True)
            cmd += ["-o", dst]
        print(f"{i}/{len(steps)} {name}", end=" ", flush=True)
        if found is not None:
            output, blobs = found
            for f, data in blobs.items():
                (dst.parent / f).write_bytes(data)
            log.write_bytes(output)
            rss, secs, fail = prior[name]["peak_rss_kib"], prior[name]["seconds"], None
            receipt["reused_checks"] += 1
        else:
            rss, secs, fail = watch([*cmd, source.resolve()], env, log)
        arts = {} if audit else {
            f.name: dict(bytes=f.stat().st_size, sha256=digest(f))
            for f in sorted(dst.parent.glob(dst.stem + ".*")) if f.is_file()}
        size = max((a["bytes"] for a in arts.values()), default=0)
        if not fail and not audit and (not dst.is_file() or not dst.stat().st_size):
            fail = "no .olean"
        if size > args.max_bytes:
            fail = f"artifact exceeds {args.max_bytes} bytes"
        output = log.read_bytes()
        if b"sorryAx" in output:
            fail = "sorryAx"
        if audit and not fail:
            count = len(re.findall(rb"(?m)^#print axioms\s", source.read_bytes()))
            if not count or output.count(b"depends on axioms:") != count:
                fail = "missing axiom output"
            changed = dependency_drift(snapshot, roots, before)
            if changed:
                fail = "base dependencies changed during replay"
                details = [f"\n{fail} ({len(changed)} paths):"] + [
                    f"  {tag}: {path}" for tag, path in changed[:24]]
                output += ("\n".join(details) + "\n").encode()
                log.write_bytes(output)
        if digest(source) != sha:
            fail = "source changed during replay"
        fail = fail or low_space(run)
        receipt["checks"].append(dict(module=name, source_sha256=sha, output_sha256=digest(log),
                                      peak_rss_kib=rss, seconds=secs, artifacts=arts, failure=fail,
                                      local_imports=sorted(uses & modules), reused=found is not None))
        receipt["complete"] = audit and not fail
        incoming = run / "REPLAY.json.new"
        incoming.write_text(json.dumps(receipt, indent=2) + "\n")
        incoming.replace(run / "REPLAY.json")
        print(f"{rss} KiB {secs}s max={size} {fail or ('REUSED' if found is not None else 'OK')}", flush=True)
        if fail:
            raise SystemExit(f"{name}: {fail}; see {log.name}")


if __name__ == "__main__":
    main()
