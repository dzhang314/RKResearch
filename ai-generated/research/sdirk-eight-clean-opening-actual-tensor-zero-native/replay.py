#!/usr/bin/env python3
"""Replay the actual clean-opening symmetric clock zero without archive duplication."""
import argparse,importlib.util,json,re,subprocess,sys,tempfile
from hashlib import file_digest,sha1,sha256
from pathlib import Path
P=Path(__file__).resolve().parent
AUDIT="SDIRK8CleanOpeningActualTensorZeroAudit"
N=lambda n:"RKCert.ReviewedNative."+n
REQUIRED={"ANCESTOR-LOCK.json","COMPILE-ORDER","NEW-ARTIFACTS","AUDIT-EXPECTATIONS","AXIOMS.out",
          "README.md","replay.py","lean/SDIRK8ClockKroneckerOriginal.lean",
          "lean/SDIRK8CleanOpeningActualTensorZero.lean","lean/"+AUDIT+".lean"}

def h(p):
 with p.open("rb") as f:return file_digest(f,"sha256").hexdigest()
def sha(b):return sha256(b).hexdigest()
def rows(b):return [(v,k) for v,k in (l.split(maxsplit=1) for l in b.decode().splitlines())]
def load(p,n):
 sys.dont_write_bytecode=True
 spec=importlib.util.spec_from_file_location(n,p);m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m

def verify_audit(data,lock):
 assert sha(data)==lock["audit_sha256"]
 pat=re.compile(rb"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*")
 seen=[];pos=0
 while pos<len(data):
  m=pat.match(data,pos);assert m,(pos,data)
  a=[] if m[2] is None else sorted(x.strip().decode() for x in m[2].split(b",") if x.strip())
  assert set(a)<={"propext","Classical.choice","Quot.sound"}
  seen.append([m[1].decode(),a]);pos=m.end()
 assert seen==lock["audit_names"] and len(seen)==10
 assert sum(bool(a) for _,a in seen)==lock["audit_dependency_lines"]==9
 assert sum(not a for _,a in seen)==lock["audit_axiom_free_lines"]==1
 return seen

def prepare(a,files):
 manifest=rows(files["SHA256SUMS"])
 assert len(manifest)==len(REQUIRED) and {k for _,k in manifest}==REQUIRED
 for v,k in manifest:assert sha(files[k])==v,k
 lock=json.loads(files["ANCESTOR-LOCK.json"]);commit=lock["public_parent"]
 assert h(a.lean)==lock["lean_executable_sha256"]
 assert sha(files["COMPILE-ORDER"])==lock["compile_order_sha256"]
 parent_dirs={}
 for label in ("norm","physical","zero"):
  v=lock["sealed_public_parents"][label]
  path=getattr(a,label+"_seal") or (a.repo/"ai-generated/research"/v["packet"])
  assert h(path/"SHA256SUMS")==v["manifest_sha256"]
  assert h(path/"COMPILE-ORDER")==v["compile_order_sha256"]
  assert h(path/v["artifact_index"])==v["artifact_index_sha256"]
  parent_dirs[label]=path
 helper=parent_dirs["physical"]/"replay.py";assert h(helper)==lock["parent_replay_sha256"]
 p=load(helper,"pinned_parent_helpers")
 local={};parent_art={};parent_label={}
 for label,d in parent_dirs.items():
  v=lock["sealed_public_parents"][label]
  for pin,k in rows((d/"COMPILE-ORDER").read_bytes()):
   f=(d/k).resolve();assert h(f)==pin,k
   if not f.stem.endswith("Audit"):
    n=N(f.stem);assert n not in local
    local[n]=f.read_bytes()
  for pin,k in rows((d/v["artifact_index"]).read_bytes()):
   assert k not in parent_art,k;parent_art[k]=pin;parent_label[k]=label
 assert set(local)==set(lock["local_parent_modules"])
 def blob(k):return subprocess.check_output(["git","-C",str(a.repo),"show",f"{commit}:{k}"])
 tree={}
 for l in subprocess.check_output(["git","-C",str(a.repo),"ls-tree","-r","-z",commit,"--","ai-generated/lean","RKResearch","RKResearch.lean"]).split(b"\0"):
  if l:
   desc,k=l.split(b"\t",1);_,kind,oid=desc.split()
   if kind==b"blob":tree[k.decode()]=oid.decode()
 def hist(path):
  assert path in tree,path
  f=a.repo/path;raw=f.read_bytes() if f.is_file() else b""
  if sha1(f"blob {len(raw)}\0".encode()+raw).hexdigest()!=tree[path]:raw=blob(path)
  assert sha1(f"blob {len(raw)}\0".encode()+raw).hexdigest()==tree[path],path
  return raw
 order=[];build_names=set();hist_build={};local_new=set()
 for line in files["COMPILE-ORDER"].decode().splitlines():
  pin,kind,k,n=line.split("\t");assert n not in build_names;build_names.add(n)
  if kind=="local":
   raw=files[k];assert Path(k).stem==n.rsplit(".",1)[-1]
   assert n not in local;local[n]=raw;local_new.add(n)
  else:
   assert kind=="historical" and p.mod_path(n)==k
   raw=hist(k);hist_build[k]=pin
  assert sha(raw)==pin,n;order.append((n,raw))
 assert len(order)==lock["compile_sources"]==46
 assert order[-1][0]==N(AUDIT)
 assert local_new==set(lock["local_new_modules"])
 assert len(hist_build)==lock["historical_rebuild_sources"]==43
 assert p.agg(hist_build)==lock["historical_rebuild_source_sha256"]
 done=set();stack=set();historical={};stock_direct=set();raws={}
 sys.setrecursionlimit(10000)
 def visit(n):
  if n in done:return
  assert n not in stack,n;stack.add(n)
  if n in local:raw=local[n]
  else:
   path=p.mod_path(n);raw=hist(path)
   if n not in build_names:historical[path]=sha(raw)
   else:assert sha(raw)==hist_build[path],path
  raws[n]=raw
  for d in p.imports(raw):
   if p.project(d):visit(d)
   else:stock_direct.add(d)
  stack.remove(n);done.add(n)
 visit(N(AUDIT))
 assert len(done)==lock["project_closure_sources_including_audit"]==1635
 assert build_names|set(local)<=done
 assert len(historical)==lock["historical_ingress_sources"]==1582
 assert p.agg(historical)==lock["historical_ingress_source_sha256"]
 for n in ("SDIRK8ProjectiveOneSilentNodalArithmetic","SDIRK8NineOriginalRegularClockGate",
           "SDIRK8RegularIntegralClockCofactor","SDIRK8CleanOpeningArchiveHead",
           "SDIRK8CleanOpeningArchiveTensorIngress"):assert N(n) not in done
 checked=set(done-build_names)
 for n,raw in order:
  assert raw==raws[n] and all(d in checked for d in p.imports(raw) if p.project(d)),n
  checked.add(n)
 assert checked==done
 assert stock_direct==set(lock["stock_direct_names"])
 assert stock_direct|set(lock["stock_required_olean_pins"])==set(lock["stock_module_names"])
 libs=sorted(a.library_root.resolve().glob("*/.lake/build/lib/lean"));assert len(libs)>=8
 stock={}
 for n in lock["stock_module_names"]:
  stem=n.replace(".","/");roots=[q for q in [a.lean.resolve().parent.parent/"lib/lean",*libs] if (q/(stem+".olean")).is_file()]
  assert roots,n
  fams=[{e:h(q/(stem+e)) for e in p.EXTS if (q/(stem+e)).is_file()} for q in roots]
  assert all(f==fams[0] for f in fams),n;stock[n]=fams[0]
  if n in lock["stock_required_olean_pins"]:assert stock[n][".olean"]==lock["stock_required_olean_pins"][n],n
 assert len(stock)==lock["stock_families"]==54 and p.object_sha(stock)==lock["stock_sha256"]
 artifacts={};old={};parts={}
 for n in sorted(done-build_names):
  stem=n.replace(".","/")
  for e in p.EXTS:
   k=stem+e;cs=[(q/k).resolve() for q in a.ancestor if (q/k).is_file()]
   assert cs,k
   v=h(cs[0]);assert all(h(f)==v for f in cs),k
   label=parent_label.get(k,"legacy")
   if label!="legacy":assert parent_art[k]==v,k
   parts.setdefault(label,{})[k]=v;old[k]=v;artifacts[k]=cs[0]
 assert {l:{"files":len(d),"sha256":p.agg(d)} for l,d in parts.items()}==lock["ancestor_partition"]
 assert len(old)==lock["ancestor_object_files"]==7945 and p.agg(old)==lock["ancestor_object_sha256"]
 new={k:v for v,k in rows(files["NEW-ARTIFACTS"])}
 assert set(new)=={n.replace(".","/")+e for n in build_names for e in p.EXTS}
 assert len(new)==lock["new_object_files"]==230 and p.agg(new)==lock["new_object_sha256"]
 assert not set(new)&set(old)
 result={**old,**new};assert len(result)==lock["result_object_files"]==8175
 assert p.agg(result)==lock["result_object_sha256"]
 verify_audit(files["AXIOMS.out"],lock)
 assert files["AUDIT-EXPECTATIONS"].decode()==f"{AUDIT} 9 {lock['audit_sha256']}\n"
 engine=blob(lock["engine_path"]);assert sha(engine)==lock["engine_sha256"]
 print("PASS 1582 historical ancestors, 7 parent-local modules, 7945 exact ancestor files, 54 stock families, and 46 new builds pinned")
 print("PASS 230 exact new artifacts, 8175 expected result, ten-name standard-only audit")
 return p,lock,libs,artifacts,order,result,engine

def main():
 ap=argparse.ArgumentParser(description=__doc__)
 for n in ("repo","lean","library-root"):ap.add_argument("--"+n,type=Path,required=True)
 for n in ("norm-seal","physical-seal","zero-seal"):ap.add_argument("--"+n,type=Path)
 ap.add_argument("--ancestor",type=Path,action="append",required=True)
 ap.add_argument("--output",type=Path);ap.add_argument("--verify-only",action="store_true")
 a=ap.parse_args()
 files={k:(P/k).read_bytes() for k in REQUIRED|{"SHA256SUMS"}}
 p,lock,libs,artifacts,order,result,engine=prepare(a,files)
 if a.verify_only:
  assert a.output is None;return
 assert a.output is not None and not a.output.exists()
 ns={"__name__":"_pinned_engine","__file__":__file__}
 exec(compile(engine,lock["engine_path"],"exec"),ns);ns["P"]=P
 def report(*args,**kw):
  if args!=("PASS: four fresh modules and both exact standard-only audits",):print(*args,**kw)
 ns["print"]=report
 with tempfile.TemporaryDirectory(prefix="actual-clean-clock-public-") as td:
  sources=[]
  for n,raw in order:
   f=Path(td)/(n.rsplit(".",1)[-1]+".lean")
   assert not f.exists();f.write_bytes(raw);sources.append(f)
  ns["build"](a.lean.resolve(),a.output.resolve(),libs,artifacts,sources)
 for k,v in result.items():assert h(a.output/k)==v,k
 ax=(a.output/(AUDIT+".log")).read_bytes();assert ax==files["AXIOMS.out"]
 verify_audit(ax,lock)
 print("PASS exact 8175-object result and ten-name standard-only actual-S audit")
if __name__=="__main__":main()
