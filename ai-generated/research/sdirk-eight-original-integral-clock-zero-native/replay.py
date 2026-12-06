#!/usr/bin/env python3
"""Replay the unconditional original integral zero; reuse the physical-core seal."""
import argparse,importlib.util,json,subprocess,sys
from hashlib import file_digest,sha1,sha256
from pathlib import Path
P=Path(__file__).resolve().parent
NAMES=["SDIRK8RegularIntegralClockCore","SDIRK8OriginalIntegralClockZero",
       "SDIRK8OriginalIntegralClockZeroAudit"]
def h(p):
 with p.open("rb") as f:return file_digest(f,"sha256").hexdigest()
def rows(p):return [(v,k) for v,k in (l.split(maxsplit=1) for l in p.read_text().splitlines())]
def main():
 ap=argparse.ArgumentParser(description=__doc__)
 for n in ("repo","lean","library-root","physical-seal"):ap.add_argument("--"+n,type=Path,required=True)
 ap.add_argument("--ancestor",type=Path,action="append",required=True)
 ap.add_argument("--output",type=Path);ap.add_argument("--verify-only",action="store_true")
 a=ap.parse_args()
 for v,k in rows(P/"SHA256SUMS"):assert h((P/k).resolve())==v,k
 lock=json.loads((P/"ANCESTOR-LOCK.json").read_text());commit=lock["public_parent"]
 assert h(a.lean)==lock["lean_executable_sha256"]
 # Reuse exact helpers from the preceding standalone proof, not copies.
 helper=a.physical_seal/"replay.py";assert h(helper)==lock["physical_parent_replay_sha256"]
 sys.dont_write_bytecode=True
 spec=importlib.util.spec_from_file_location("pinned_parent_helpers",helper)
 p=importlib.util.module_from_spec(spec);spec.loader.exec_module(p)
 assert h(a.physical_seal/"NEW-ARTIFACTS")==lock["physical_parent_artifact_order_sha256"]
 parent_arts={k:v for v,k in rows(a.physical_seal/"NEW-ARTIFACTS")}
 core=lock["physical_parent_core_module"];coredata=None
 for v,k in rows(a.physical_seal/"COMPILE-ORDER"):
  f=(a.physical_seal/k).resolve()
  if "RKCert.ReviewedNative."+f.stem==core:
   assert v==lock["physical_parent_core_source_sha256"] and h(f)==v
   coredata=f.read_bytes()
 assert coredata is not None
 def blob(k):return subprocess.check_output(["git","-C",str(a.repo),"show",f"{commit}:{k}"])
 raw_tree=subprocess.check_output(["git","-C",str(a.repo),"ls-tree","-r","-z",commit,"--","ai-generated/lean","RKResearch","RKResearch.lean"])
 tree={}
 for l in raw_tree.split(b"\0"):
  if l:
   d,k=l.split(b"\t",1);_,kind,oid=d.split()
   if kind==b"blob":tree[k.decode()]=oid.decode()
 def hist(path):
  assert path in tree,path
  f=a.repo/path;raw=f.read_bytes() if f.is_file() else b""
  if sha1(f"blob {len(raw)}\0".encode()+raw).hexdigest()!=tree[path]:raw=blob(path)
  assert sha1(f"blob {len(raw)}\0".encode()+raw).hexdigest()==tree[path],path
  return raw
 sources=[]
 for v,k in rows(P/"COMPILE-ORDER"):
  f=(P/k).resolve();assert h(f)==v,k;sources.append(f)
 assert [f.stem for f in sources]==NAMES
 own={"RKCert.ReviewedNative."+f.stem:f.read_bytes() for f in sources}
 local={**own,core:coredata};done=set();stack=set();historical={};direct=set()
 sys.setrecursionlimit(10000)
 def visit(n):
  if n in done:return
  assert n not in stack,n;stack.add(n)
  if n in local:raw=local[n]
  else:
   path=p.mod_path(n);raw=hist(path);historical[path]=sha256(raw).hexdigest()
  for d in p.imports(raw):
   if p.project(d):visit(d)
   else:direct.add(d)
  stack.remove(n);done.add(n)
 visit("RKCert.ReviewedNative."+NAMES[-1])
 assert len(historical)==1513 and p.agg(historical)==lock["historical_ingress_source_sha256"]
 assert len(done)==1517 and set(local)<=done
 assert "RKCert.ReviewedNative.SDIRK8NineOriginalRegularClockGate" not in done
 assert "RKCert.ReviewedNative.SDIRK8RegularIntegralClockCofactor" not in done
 assert "RKCert.ReviewedNative.SDIRK8ProjectiveOneSilentNodalArithmetic" not in done
 libs=sorted(a.library_root.resolve().glob("*/.lake/build/lib/lean"));assert len(libs)>=8
 assert direct<=set(lock["stock_module_names"])
 stocks={}
 for n in lock["stock_module_names"]:
  stem=n.replace(".","/");roots=[q for q in [a.lean.resolve().parent.parent/"lib/lean",*libs] if (q/(stem+".olean")).is_file()]
  assert roots,n
  fams=[{e:h(q/(stem+e)) for e in p.EXTS if (q/(stem+e)).is_file()} for q in roots]
  assert all(f==fams[0] for f in fams),n;stocks[n]=fams[0]
 assert len(stocks)==47 and p.object_sha(stocks)==lock["stock_sha256"]
 artifacts={};legacy={}
 for n in sorted(done-set(own)):
  stem=n.replace(".","/")
  for e in p.EXTS:
   k=stem+e;cs=[(q/k).resolve() for q in a.ancestor if (q/k).is_file()]
   assert cs,k
   v=h(cs[0]);assert all(h(f)==v for f in cs),k
   if n==core:assert parent_arts[k]==v,k
   else:legacy[k]=v
   artifacts[k]=cs[0]
 assert len(legacy)==7565 and p.agg(legacy)==lock["historical_ingress_object_sha256"]
 old={k:h(f) for k,f in artifacts.items()};assert len(old)==7570 and p.agg(old)==lock["ancestor_sha256"]
 new={k:v for v,k in rows(P/"NEW-ARTIFACTS")};assert len(new)==15 and p.agg(new)==lock["new_sha256"] and not set(new)&set(old)
 result={**old,**new};assert len(result)==7585 and p.agg(result)==lock["result_sha256"]
 engine=blob(lock["engine_path"]);assert sha256(engine).hexdigest()==lock["engine_sha256"]
 print("PASS exact 1513 historical sources, 7570 ancestor objects including physical core, 47 stock and three ZERO sources",flush=True)
 if a.verify_only:
  assert a.output is None;return
 assert a.output is not None and not a.output.exists()
 ns={"__name__":"_pinned_engine","__file__":__file__}
 exec(compile(engine,lock["engine_path"],"exec"),ns);ns["P"]=P
 def report(*args,**kw):
  if args!=("PASS: four fresh modules and both exact standard-only audits",):print(*args,**kw)
 ns["print"]=report
 ns["build"](a.lean.resolve(),a.output.resolve(),libs,artifacts,sources)
 for k,v in result.items():assert h(a.output/k)==v,k
 assert (a.output/"SDIRK8OriginalIntegralClockZeroAudit.log").read_bytes()==(P/"AXIOMS.out").read_bytes()
 print("PASS exact 7585-object result and four-name standard-only ZERO audit")
if __name__=="__main__":main()
