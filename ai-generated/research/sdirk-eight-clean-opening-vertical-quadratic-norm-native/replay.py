#!/usr/bin/env python3
"""Replay the scoped two vertical-form exclusions without copying old inputs."""
import argparse,json,subprocess,sys,tempfile
from pathlib import Path
from hashlib import file_digest,sha256

P=Path(__file__).resolve().parent
REL=Path("RKCert/ReviewedNative")
NAMES=["PolynomialQuadraticNormProjection","SDIRK8CleanOpeningVerticalOneGuard",
       "SDIRK8CleanOpeningVerticalTwoGuard","SDIRK8CleanOpeningVerticalGuardAudit"]

def h(p):
    with p.open("rb") as f:return file_digest(f,"sha256").hexdigest()

def rows(p):return [(v,k) for v,k in (l.split(maxsplit=1) for l in p.read_text().splitlines())]

def agg(d):return sha256("".join(f"{v}  {k}\n" for k,v in sorted(d.items())).encode()).hexdigest()

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    for n in ("repo","lean","library-root"):ap.add_argument("--"+n,type=Path,required=True)
    ap.add_argument("--ancestor",type=Path,action="append",required=True)
    ap.add_argument("--output",type=Path)
    ap.add_argument("--verify-only",action="store_true")
    a=ap.parse_args()
    for v,k in rows(P/"SHA256SUMS"):assert h((P/k).resolve())==v,k
    lock=json.loads((P/"ANCESTOR-LOCK.json").read_text())
    assert h(a.lean)==lock["lean_executable_sha256"]
    assert h(P/"PUBLIC-SOURCE-ORDER")==lock["public_source_order_sha256"]
    def blob(k):return subprocess.check_output(["git","-C",str(a.repo),"show",f"{lock['public_parent']}:{k}"])
    for v,k in rows(P/"PUBLIC-SOURCE-ORDER"):assert sha256(blob(k)).hexdigest()==v,k
    data=blob(lock["fresh_public_source"]);assert sha256(data).hexdigest()==lock["fresh_public_source_sha256"]
    libs=sorted(a.library_root.resolve().glob("*/.lake/build/lib/lean"));assert len(libs)>=8
    for mod,family in lock["stock"].items():
        stem=mod.replace(".","/")
        roots=[q for q in [a.lean.resolve().parent.parent/"lib/lean",*libs] if (q/(stem+".olean")).is_file()]
        assert roots,mod
        for q in roots:
            for e,v in family.items():assert h(q/(stem+e))==v,(mod,e)
    sources=[]
    for v,k in rows(P/"COMPILE-ORDER"):
        f=(P/k).resolve();assert h(f)==v,k;sources.append(f)
    assert [f.stem for f in sources]==NAMES
    assert h(P/"generate.py")==lock["generator_sha256"]
    subprocess.run([sys.executable,str(P/"generate.py"),"--repo",str(a.repo)],check=True)
    expected={k:v for v,k in rows(P/"ARTIFACTS")}
    assert len(expected)==80 and agg(expected)==lock["result_object_sha256"]
    stems=[str(REL/n) for n in NAMES+["SDIRK8SingularProjectionTwoData"]]
    ingress={k:v for k,v in expected.items() if not any(k.startswith(s+".") for s in stems)}
    assert len(ingress)==55 and agg(ingress)==lock["ancestor_object_sha256"]
    artifacts={}
    for k,v in ingress.items():
        cs=[(q/k).resolve() for q in a.ancestor if (q/k).is_file()]
        assert cs and all(h(p)==v for p in cs),k;artifacts[k]=cs[0]
    engine=blob(lock["engine_path"]);assert sha256(engine).hexdigest()==lock["engine_sha256"]
    print("PASS exact 55-object ingress, five build sources, both regenerated quadratic norm witnesses",flush=True)
    if a.verify_only:
        assert a.output is None;return
    assert a.output is not None and not a.output.exists()
    ns={"__name__":"_pinned_engine","__file__":__file__}
    exec(compile(engine,lock["engine_path"],"exec"),ns)
    ns["P"]=P
    def report(*args,**kw):
        if args!=("PASS: four fresh modules and both exact standard-only audits",):print(*args,**kw)
    ns["print"]=report
    with tempfile.TemporaryDirectory(prefix="clean-two-data-") as t:
        f=Path(t)/"SDIRK8SingularProjectionTwoData.lean";f.write_bytes(data)
        ns["build"](a.lean.resolve(),a.output.resolve(),libs,artifacts,sources[:2]+[f]+sources[2:])
    for k,v in expected.items():assert h(a.output/k)==v,k
    assert (a.output/"SDIRK8CleanOpeningVerticalGuardAudit.log").read_bytes()==(P/"AXIOMS.out").read_bytes()
    print("PASS exact 80-object result and three-declaration standard-only audit")
if __name__=="__main__":main()
