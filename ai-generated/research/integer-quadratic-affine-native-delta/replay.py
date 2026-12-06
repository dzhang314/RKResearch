#!/usr/bin/env python3
"""Replay the three-source generic quadratic affine prefix delta."""
import argparse, json, subprocess
from pathlib import Path
from hashlib import file_digest,sha256

P=Path(__file__).resolve().parent
REL=Path("RKCert/ReviewedNative")
NAMES=["IntegerQuadraticAffineWord.lean","IntegerQuadraticAffineEnvelope.lean","IntegerQuadraticAffineAudit.lean"]


def h(p):
    with p.open("rb") as f:return file_digest(f,"sha256").hexdigest()


def rows(p):
    return [(a,b) for a,b in (x.split(maxsplit=1) for x in p.read_text().splitlines())]


def agg(d):
    return sha256("".join(f"{v}  {k}\n" for k,v in sorted(d.items())).encode()).hexdigest()


def main():
    a=argparse.ArgumentParser(description=__doc__)
    for n in ("repo","lean","library-root","prefix-source"):a.add_argument("--"+n,type=Path,required=True)
    a.add_argument("--ancestor",type=Path,action="append",required=True)
    a.add_argument("--output",type=Path)
    a.add_argument("--verify-only",action="store_true")
    x=a.parse_args()
    for sha,name in rows(P/"SHA256SUMS"):
        assert h((P/name).resolve())==sha,name
    lock=json.loads((P/"ANCESTOR-LOCK.json").read_text())
    assert h(x.lean)==lock["lean_executable_sha256"]
    assert h(x.prefix_source)==lock["prefix_public_or_sealed_source_sha256"]
    assert h(P/"PUBLIC-SOURCE-ORDER")==lock["public_source_order_sha256"]
    def blob(n):
        return subprocess.check_output(["git","-C",str(x.repo),"show",f"{lock['public_parent']}:{n}"])
    for sha,name in rows(P/"PUBLIC-SOURCE-ORDER"):
        assert sha256(blob(name)).hexdigest()==sha,name
    libs=sorted(x.library_root.resolve().glob("*/.lake/build/lib/lean"))
    assert len(libs)>=8
    for mod,family in lock["stock"].items():
        stem=mod.replace(".","/")
        roots=[q for q in [x.lean.resolve().parent.parent/"lib/lean",*libs] if (q/(stem+".olean")).is_file()]
        assert roots,mod
        for q in roots:
            for e,v in family.items():assert h(q/(stem+e))==v,(mod,e)
    sources=[]
    for sha,name in rows(P/"COMPILE-ORDER"):
        f=(P/name).resolve()
        assert f.is_file() and h(f)==sha,name
        sources.append(f)
    assert [f.name for f in sources]==NAMES
    expected={name:sha for sha,name in rows(P/"REBUILT-ARTIFACTS")}
    assert len(expected)==lock["result_object_files"] and agg(expected)==lock["result_object_sha256"]
    stems=[str(REL/n[:-5]) for n in NAMES]
    ingress={k:v for k,v in expected.items() if not any(k.startswith(s+".") for s in stems)}
    assert len(ingress)==lock["ancestor_object_files"] and agg(ingress)==lock["ancestor_object_sha256"]
    artifacts={}
    for k,v in ingress.items():
        cs=[(q/k).resolve() for q in x.ancestor if (q/k).is_file()]
        assert cs and all(h(p)==v for p in cs),k
        artifacts[k]=cs[0]
    engine=blob(lock["engine_path"])
    assert sha256(engine).hexdigest()==lock["engine_sha256"]
    print("PASS exact 15-object ingress, three new source pins, historical parents and stock families",flush=True)
    if x.verify_only:
        assert x.output is None
        return
    assert x.output is not None and not x.output.exists()
    ns={"__name__":"_pinned_engine","__file__":__file__}
    exec(compile(engine,lock["engine_path"],"exec"),ns)
    ns["P"]=P
    def report(*args,**kw):
        if args!=("PASS: four fresh modules and both exact standard-only audits",):print(*args,**kw)
    ns["print"]=report
    ns["build"](x.lean.resolve(),x.output.resolve(),libs,artifacts,sources)
    for k,v in expected.items():assert h(x.output/k)==v,k
    assert (x.output/"IntegerQuadraticAffineAudit.log").read_bytes()==(P/"AXIOMS.out").read_bytes()
    print("PASS exact 30-object result and four-declaration standard-only audit")


if __name__=="__main__":main()
