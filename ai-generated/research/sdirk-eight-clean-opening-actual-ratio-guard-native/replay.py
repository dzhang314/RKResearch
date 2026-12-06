#!/usr/bin/env python3
"""Reproduce the exact clean physical guard without duplicating ancestry tables."""
import argparse,json,re,subprocess,sys,tempfile
from hashlib import file_digest,sha1,sha256
from pathlib import Path
P=Path(__file__).resolve().parent
REL=Path("RKCert/ReviewedNative")
EXTS=(".olean",".olean.private",".olean.server",".ir",".ir.sig")
IMP=re.compile(rb"^(?:(?:public|meta)[ \t]+)*import[ \t]+([^\r\n]+)$",re.M)
NAMES=["SDIRK8NineOriginalRegularClockCore","SDIRK8CleanOpeningActualRatioGuard","SDIRK8CleanOpeningActualRatioGuardAudit"]

def h(p):
 with p.open("rb") as f:return file_digest(f,"sha256").hexdigest()
def rows(p):return [(v,k) for v,k in (l.split(maxsplit=1) for l in p.read_text().splitlines())]
def agg(d):return sha256("".join(f"{v}  {k}\n" for k,v in sorted(d.items())).encode()).hexdigest()
def object_sha(d):return sha256(json.dumps(d,sort_keys=True,separators=(",",":")).encode()).hexdigest()
def imports(data):
 return [n for l in IMP.findall(data) for n in re.split(rb"--|/-",l,maxsplit=1)[0].decode().split()]
def project(n):return n in ("RKCert","RKResearch") or n.startswith(("RKCert.","RKResearch."))
def mod_path(n):
 k=n.replace(".","/")+".lean"
 return "ai-generated/lean/"+k if n=="RKCert" or n.startswith("RKCert.") else k
def histmodule(path):
 k=Path(path)
 if k.is_relative_to("ai-generated/lean"):k=k.relative_to("ai-generated/lean")
 return str(k.with_suffix("")).replace("/",".")
def main():
 ap=argparse.ArgumentParser(description=__doc__)
 for n in ("repo","lean","library-root","norm-seal"):ap.add_argument("--"+n,type=Path,required=True)
 ap.add_argument("--ancestor",type=Path,action="append",required=True)
 ap.add_argument("--output",type=Path);ap.add_argument("--verify-only",action="store_true")
 a=ap.parse_args()
 for v,k in rows(P/"SHA256SUMS"):assert h((P/k).resolve())==v,k
 lock=json.loads((P/"ANCESTOR-LOCK.json").read_text());commit=lock["public_parent"]
 assert h(a.lean)==lock["lean_executable_sha256"] and h(P/"PUBLIC-REBUILD-ORDER")==lock["public_rebuild_order_sha256"]
 def blob(k):return subprocess.check_output(["git","-C",str(a.repo),"show",f"{commit}:{k}"])
 raw_tree=subprocess.check_output(["git","-C",str(a.repo),"ls-tree","-r","-z",commit,"--","ai-generated/lean","RKResearch","RKResearch.lean"])
 tree={}
 for l in raw_tree.split(b"\0"):
  if l:
   desc,k=l.split(b"\t",1);_,kind,oid=desc.split()
   if kind==b"blob":tree[k.decode()]=oid.decode()
 def hist(path):
  assert path in tree,path
  f=a.repo/path;data=f.read_bytes() if f.is_file() else b""
  if sha1(f"blob {len(data)}\0".encode()+data).hexdigest()!=tree[path]:data=blob(path)
  assert sha1(f"blob {len(data)}\0".encode()+data).hexdigest()==tree[path],path
  return data
 sources=[]
 for v,k in rows(P/"COMPILE-ORDER"):
  f=(P/k).resolve();assert h(f)==v,k;sources.append(f)
 assert [f.stem for f in sources]==NAMES
 own={"RKCert.ReviewedNative."+f.stem:f.read_bytes() for f in sources}
 old_rebuild=[]
 for v,k in rows(P/"PUBLIC-REBUILD-ORDER"):
  data=hist(k);assert sha256(data).hexdigest()==v,k
  old_rebuild.append((histmodule(k),Path(k).name,data))
 assert len(old_rebuild)==9
 build_names=set(own)|{n for n,_,_ in old_rebuild}
 # Parent paths may move on canonicalization; exact source and artifact
 # bytes, not an unstable checkout-relative path, are the reusable pin.
 assert h(a.norm_seal/"ARTIFACTS")==lock["norm_parent_artifact_order_sha256"]
 parent_arts={k:v for v,k in rows(a.norm_seal/"ARTIFACTS")}
 norm={}
 for v,k in rows(a.norm_seal/"COMPILE-ORDER"):
  f=(a.norm_seal/k).resolve();n="RKCert.ReviewedNative."+f.stem
  if n in lock["norm_parent_new_source_pins"]:
   assert v==lock["norm_parent_new_source_pins"][n] and h(f)==v,n
   norm[n]=f.read_bytes()
 assert set(norm)==set(lock["norm_parent_new_source_pins"])
 norm_names=set(lock["norm_parent_modules"])
 local={**own,**norm}
 hist_ingress={};done=set();stack=set();stock_direct=set()
 sys.setrecursionlimit(10000)
 def visit(n):
  if n in done:return
  assert n not in stack,n;stack.add(n)
  if n in local:raw=local[n]
  else:
   path=mod_path(n);raw=hist(path)
   if n not in build_names and n not in norm_names:hist_ingress[path]=sha256(raw).hexdigest()
  for d in imports(raw):
   if project(d):visit(d)
   else:stock_direct.add(d)
  stack.remove(n);done.add(n)
 visit("RKCert.ReviewedNative."+NAMES[-1])
 assert len(hist_ingress)==lock["historical_ingress_sources"]==1537 and agg(hist_ingress)==lock["historical_ingress_source_sha256"]
 assert build_names|norm_names<=done and len(done)==1553
 assert "RKCert.ReviewedNative.SDIRK8ProjectiveOneSilentNodalArithmetic" not in done
 assert "RKCert.ReviewedNative.SDIRK8NineOriginalRegularClockGate" not in done
 libs=sorted(a.library_root.resolve().glob("*/.lake/build/lib/lean"));assert len(libs)>=8
 assert stock_direct<=set(lock["stock_module_names"])
 stock={}
 for n in lock["stock_module_names"]:
  stem=n.replace(".","/")
  roots=[q for q in [a.lean.resolve().parent.parent/"lib/lean",*libs] if (q/(stem+".olean")).is_file()]
  assert roots,n
  fams=[{e:h(q/(stem+e)) for e in EXTS if (q/(stem+e)).is_file()} for q in roots]
  assert all(f==fams[0] for f in fams),n
  stock[n]=fams[0]
 assert len(stock)==50 and object_sha(stock)==lock["stock_sha256"]
 artifacts={};legacy_arts={}
 for n in sorted(done-build_names):
  stem=n.replace(".","/")
  for e in EXTS:
   k=stem+e;cs=[(q/k).resolve() for q in a.ancestor if (q/k).is_file()]
   assert cs,k
   v=h(cs[0]);assert all(h(p)==v for p in cs),k
   if n in norm_names:assert parent_arts[k]==v,k
   else:legacy_arts[k]=v
   artifacts[k]=cs[0]
 assert len(legacy_arts)==7685 and agg(legacy_arts)==lock["historical_ingress_object_sha256"]
 ar={k:h(f) for k,f in artifacts.items()};assert len(ar)==7705 and agg(ar)==lock["ancestor_object_sha256"]
 new={k:v for v,k in rows(P/"NEW-ARTIFACTS")};assert len(new)==60 and agg(new)==lock["new_object_sha256"] and not set(ar)&set(new)
 result={**ar,**new};assert len(result)==7765 and agg(result)==lock["result_object_sha256"]
 engine=blob(lock["engine_path"]);assert sha256(engine).hexdigest()==lock["engine_sha256"]
 print("PASS exact historical closure1537, object ingress7705, norm delta20, 12 build sources and 50 stock families",flush=True)
 if a.verify_only:
  assert a.output is None;return
 assert a.output is not None and not a.output.exists()
 ns={"__name__":"_pinned_engine","__file__":__file__}
 exec(compile(engine,lock["engine_path"],"exec"),ns)
 ns["P"]=P
 def report(*args,**kw):
  if args!=("PASS: four fresh modules and both exact standard-only audits",):print(*args,**kw)
 ns["print"]=report
 with tempfile.TemporaryDirectory(prefix="physical-clean-guard-public-") as td:
  old=[]
  for _,name,data in old_rebuild:
   p=Path(td)/name;p.write_bytes(data);old.append(p)
  ns["build"](a.lean.resolve(),a.output.resolve(),libs,artifacts,sources[:1]+old+sources[1:])
 for k,v in result.items():assert h(a.output/k)==v,k
 assert (a.output/"SDIRK8CleanOpeningActualRatioGuardAudit.log").read_bytes()==(P/"AXIOMS.out").read_bytes()
 print("PASS exact 7765-object result and four-name standard-only physical audit")
if __name__=="__main__":main()
