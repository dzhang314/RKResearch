#!/usr/bin/env python3
"""Consolidated replay of the three exact literal clock center blocks."""
import argparse,json,subprocess,tempfile,sys
from pathlib import Path
from hashlib import file_digest,sha256

P=Path(__file__).resolve().parent
REL=Path("RKCert/ReviewedNative")
EXTS=[".olean",".olean.private",".olean.server",".ir",".ir.sig"]


def h(p):
    with p.open("rb") as f:return file_digest(f,"sha256").hexdigest()


def rows(p):
    return [(a,b) for a,b in (ln.split(maxsplit=1) for ln in p.read_text().splitlines())]


def agg(d):
    return sha256("".join(f"{v}  {k}\n" for k,v in sorted(d.items())).encode()).hexdigest()


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    for n in ("repo","lean","library-root","generic-artifact-order"):
        ap.add_argument("--"+n,type=Path,required=True)
    ap.add_argument("--ancestor",type=Path,action="append",required=True)
    ap.add_argument("--output",type=Path)
    ap.add_argument("--verify-only",action="store_true")
    a=ap.parse_args()
    for v,k in rows(P/"SHA256SUMS"):
        assert h((P/k).resolve())==v,k
    lock=json.loads((P/"ANCESTOR-LOCK.json").read_text())
    assert h(a.lean)==lock["lean_executable_sha256"]
    assert h(a.generic_artifact_order)==lock["generic_parent_artifact_order_sha256"]
    assert h(P/"PUBLIC-SOURCE-ORDER")==lock["public_source_order_sha256"]
    assert h(P/"REGENERATE")==lock["regenerate_order_sha256"]
    def blob(n):
        return subprocess.check_output(["git","-C",str(a.repo),"show",f"{lock['public_parent']}:{n}"])
    public=[]
    for v,k in rows(P/"PUBLIC-SOURCE-ORDER"):
        data=blob(k);assert sha256(data).hexdigest()==v,k
        public.append((Path(k).name,data))
    assert [n for n,_ in public]==[f"SDIRK8ValuationClockP{i:02d}.lean" for i in range(19)]
    libs=sorted(a.library_root.resolve().glob("*/.lake/build/lib/lean"))
    assert len(libs)>=8
    for mod,family in lock["stock"].items():
        stem=mod.replace(".","/")
        roots=[q for q in [a.lean.resolve().parent.parent/"lib/lean",*libs] if (q/(stem+".olean")).is_file()]
        assert roots,mod
        for q in roots:
            for e,v in family.items():assert h(q/(stem+e))==v,(mod,e)
    leaves=[]
    for v,k in rows(P/"COMPILE-ORDER"):
        f=(P/k).resolve();assert f.is_file() and h(f)==v,k
        leaves.append(f)
    assert len(leaves)==13 and len({p.name for p in leaves})==13
    gen=P/"generate-literal-slice-block.py";assert h(gen)==lock["generator_sha256"]
    covered=[]
    for ln in (P/"REGENERATE").read_text().splitlines():
        c,start,stop,k,pin=ln.split()
        f=(P/k).resolve();assert f in leaves and h(f)==pin
        subprocess.run([sys.executable,str(gen),"--repo",str(a.repo),"--center",c,
                        "--start",start,"--stop",stop,"--output",str(f),"--verify-only"],check=True)
        covered.extend((c,r) for r in range(int(start),int(stop)+1))
    assert len(covered)==len(set(covered))==20
    assert set(covered)==({("zero",i) for i in range(1,13)}
                       |{("one",i) for i in range(4)}
                       |{("half",i) for i in range(4)})
    prow={k:v for v,k in rows(a.generic_artifact_order)}
    parent={}
    for n in lock["generic_parent_modules"]:
        for e in EXTS:
            k=str(REL/n)+e;assert k in prow;parent[k]=prow[k]
    assert len(parent)==lock["ancestor_object_files"]==25 and agg(parent)==lock["ancestor_object_sha256"]
    artifacts={}
    for k,v in parent.items():
        cs=[(q/k).resolve() for q in a.ancestor if (q/k).is_file()]
        assert cs and all(h(p)==v for p in cs),k
        artifacts[k]=cs[0]
    new={k:v for v,k in rows(P/"REBUILT-NEW-ARTIFACTS")}
    assert len(new)==lock["new_object_files"]==160 and agg(new)==lock["new_object_sha256"]
    assert not set(new)&set(parent)
    expected={**parent,**new}
    assert len(expected)==lock["result_object_files"]==185 and agg(expected)==lock["result_object_sha256"]
    engine=blob(lock["engine_path"]);assert sha256(engine).hexdigest()==lock["engine_sha256"]
    print("PASS exact 25-object generic ingress, 19 historical rows, 13 new sources, 20 regenerated slices",flush=True)
    if a.verify_only:
        assert a.output is None
        return
    assert a.output is not None and not a.output.exists()
    ns={"__name__":"_pinned_engine","__file__":__file__}
    exec(compile(engine,lock["engine_path"],"exec"),ns)
    ns["P"]=P
    def report(*args,**kw):
        if args!=("PASS: four fresh modules and both exact standard-only audits",):print(*args,**kw)
    ns["print"]=report
    with tempfile.TemporaryDirectory(prefix="literal-clock-public-rows-") as td:
        temp=Path(td);source_paths=[]
        for n,data in public:
            p=temp/n;p.write_bytes(data);source_paths.append(p)
        ns["build"](a.lean.resolve(),a.output.resolve(),libs,artifacts,source_paths+leaves)
    for k,v in expected.items():assert h(a.output/k)==v,k
    assert (a.output/"SDIRK8CleanOpeningClockLiteralAudit.log").read_bytes()==(P/"PILOT-AXIOMS.out").read_bytes()
    assert (a.output/"SDIRK8CleanOpeningClockLiteralCentersAudit.log").read_bytes()==(P/"AXIOMS.out").read_bytes()
    print("PASS exact 185-object result, literal coefficient endpoints and both standard-only audits")


if __name__=="__main__":main()
