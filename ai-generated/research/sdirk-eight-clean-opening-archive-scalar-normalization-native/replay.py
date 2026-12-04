"""Replay the four new sources against a byte-pinned public ancestor closure."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import time

P = Path(__file__).resolve().parent
COMMIT = "d4b35e23349e7005bc168e6b7a2ca777b3624440"
ROOT = Path("ai-generated/lean")
ARTIFACT_SUFFIXES = (".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig")
LIB_NAMES = ("lean-toolchain", "lake-manifest.json", "lakefile.toml")
STANDARD = {b"propext", b"Classical.choice", b"Quot.sound"}
IM = re.compile(rb"^(?:(?:public|meta)[ \t]+)*import[ \t]+([^\r\n]+)$", re.M)

def digest(p):
    with p.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()

def aggregate(hashes):
    h = hashlib.sha256()
    for name, value in sorted(hashes.items()):
        h.update(f"{value}  {name}\n".encode())
    return h.hexdigest()

def load_rows():
    result = []
    for line in (P/"COMPILE-ORDER").read_text().splitlines():
        h, rel = line.split()
        f = (P/rel).resolve()
        assert digest(f) == h and f.parent in {P/"lean", (P/"../../lean/RKCert/ReviewedNative").resolve()}, f
        result.append(f)
    assert len(result) == len({f.name for f in result}) == 4
    return result

def prepare(repo, overlays, sources):
    local = {f"RKCert/ReviewedNative/{p.name}":p for p in sources}
    result = subprocess.check_output(["git","-C",str(repo),"ls-tree","-r","-z",COMMIT,"--",str(ROOT),"RKResearch","RKResearch.lean"])
    tree = {}
    for entry in result.split(b"\0"):
        if entry:
            descr, name = entry.split(b"\t", 1)
            _, kind, oid = descr.split()
            if kind == b"blob":
                path=Path(name.decode())
                rel=path.relative_to(ROOT) if path.is_relative_to(ROOT) else path
                tree[rel.as_posix()] = oid.decode()

    base = repo/ROOT
    hashes = {}
    ancestors = {}
    visited = set()

    def checked_blob(rel):
        b = ((repo if rel.startswith("RKResearch/") or rel=="RKResearch.lean" else base)/rel).read_bytes()
        blob = hashlib.sha1(f"blob {len(b)}\0".encode()+b).hexdigest()
        assert blob == tree[rel], (rel, "differs from the pinned public parent")
        return b

    def visit(rel):
        if rel in visited:
            return
        visited.add(rel)
        if rel in local:
            data = local[rel].read_bytes()
        else:
            data = checked_blob(rel)
            hashes[rel] = hashlib.sha256(data).hexdigest()
            ancestors[rel] = Path(rel)
        for line in IM.findall(data):
            code = re.split(rb"--|/-",line,maxsplit=1)[0]
            for name in code.decode().split():
                if any(name==x or name.startswith(x+".") for x in ("RKCert","RKResearch")):
                    visit(name.replace(".","/")+".lean")
    for rel in local:
        visit(rel)
    for rel in LIB_NAMES:
        hashes[rel] = hashlib.sha256(checked_blob(rel)).hexdigest()

    artifacts = {}
    for rel, f in sorted(ancestors.items()):
        stem = f.with_suffix("").as_posix()
        candidates = [(b, b/f) for b in overlays if (b/(stem+".olean")).is_file()]
        assert candidates, (rel, "no ancestor object")
        b, source = candidates[0]
        if source.is_file():
            assert digest(source) == hashes[rel], (source, "overlay source differs from the pin")
        for ext in ARTIFACT_SUFFIXES:
            path = stem+ext
            if (b/path).is_file():
                artifacts[path] = (b/path).resolve()
    stamp = {
        "public_parent": COMMIT, "pinned_ancestor_sources": len(ancestors),
        "repo_source_and_lock_sha256": aggregate(hashes),
        "ancestor_object_files": len(artifacts),
        "ancestor_object_sha256": aggregate({name:digest(p) for name,p in artifacts.items()}),
    }
    return stamp,artifacts

def build(lean, out, libs, artifacts, sources):
    R=out/"RKCert/ReviewedNative"
    R.mkdir(parents=True)
    for rel,path in artifacts.items():
        target=out/rel
        target.parent.mkdir(parents=True,exist_ok=True)
        target.symlink_to(path)
    env=dict(os.environ,LEAN_PATH=":".join(map(str,[out,*libs])))
    expected={}
    for line in (P/"AUDIT-EXPECTATIONS").read_text().splitlines():
        name, size, h = line.split()
        expected[name]=(int(size),h)
    audit_seen=set()
    for source in sources:
        new=R/source.name
        assert not new.exists() and not new.with_suffix(".olean").exists(),new
        new.write_bytes(source.read_bytes())
        log=out/(new.stem+".log")
        rss=0
        stop=None
        start=time.monotonic()
        with log.open("wb") as fp:
            child=subprocess.Popen([str(lean),"-j1","--root=.","-o",
                str(new.relative_to(out).with_suffix(".olean")),str(new.relative_to(out))],
                cwd=out,env=env,stdout=fp,stderr=subprocess.STDOUT,start_new_session=True)
            try:
                while True:
                    done, status, usage=os.wait4(child.pid,os.WNOHANG)
                    if done:
                        break
                    try:
                        match=re.search(r"^VmRSS:\s+(\d+)",Path(f"/proc/{child.pid}/status").read_text(),re.M)
                    except FileNotFoundError:
                        match=None
                    if match:
                        rss=max(rss,int(match[1]))
                    if rss>=3000000 or time.monotonic()-start>=30:
                        stop="resource cap"
                        os.killpg(child.pid,signal.SIGKILL)
                        _,status,usage=os.wait4(child.pid,0)
                        break
                    time.sleep(.025)
                child.returncode=os.waitstatus_to_exitcode(status)
            finally:
                if child.returncode is None:
                    os.killpg(child.pid,signal.SIGKILL)
                    child.wait()
        peak=max(rss,usage.ru_maxrss)
        data=log.read_bytes()
        print(new.name,f"{time.monotonic()-start:.3f}s",f"{peak} KiB",flush=True)
        assert not stop and child.returncode==0 and peak<3*1024**2,(new,stop,data)
        if new.stem in expected:
            count, sha=expected[new.stem]
            assert hashlib.sha256(data).hexdigest()==sha,(new,data)
            pairs=re.findall(rb"^'([^']+)' depends on axioms: \[(.*?)\]",data,re.M|re.S)
            assert len(pairs)==len({name for name,_ in pairs})==count,(new,data)
            assert all({x.strip() for x in axioms.split(b",")}<=STANDARD for _,axioms in pairs),(new,data)
            assert b"warning:" not in data and b"error:" not in data,(new,data)
            audit_seen.add(new.stem)
        else:
            assert not data,(new,data)
    assert audit_seen==set(expected)
    print("PASS: four fresh modules and both exact standard-only audits")

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repo",type=Path,required=True)
    p.add_argument("--ancestor",type=Path,action="append",required=True,
        help="Independently verified object overlay, in the recorded priority order")
    p.add_argument("--lean",type=Path,required=True)
    p.add_argument("--library-root",type=Path)
    p.add_argument("--output",type=Path)
    p.add_argument("--describe",action="store_true",
        help="Print current ancestry fingerprints without launching Lean")
    p.add_argument("--verify-only",action="store_true")
    a=p.parse_args()
    sources=load_rows()
    stamp,artifacts=prepare(a.repo.resolve(),[b.resolve() for b in a.ancestor],sources)
    stamp["lean_executable_sha256"]=digest(a.lean.resolve())
    if a.describe:
        assert not a.output
        print(json.dumps(stamp,sort_keys=True,indent=2))
        return
    for line in (P/"SHA256SUMS").read_text().splitlines():
        h, f=line.split(maxsplit=1)
        assert digest(P/f)==h,f
    expected=json.loads((P/"ANCESTOR-LOCK.json").read_text())
    assert stamp==expected,(stamp,expected)
    if a.verify_only:
        print("PASS: source/lock pins and exact ancestor object bytes")
        return
    assert a.library_root and a.output
    libs=sorted(a.library_root.resolve().glob("*/.lake/build/lib/lean"))
    assert len(libs)>=8
    build(a.lean.resolve(),a.output.resolve(),libs,artifacts,sources)

if __name__=="__main__":
    main()
