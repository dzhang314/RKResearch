#!/usr/bin/env python3
"""Exact actual weighted blowup and initial-form delta."""
import argparse,importlib.util,json,os,re,subprocess,sys,tempfile
from pathlib import Path
from hashlib import file_digest,sha256
P=Path(__file__).resolve().parent
N=lambda n:"RKCert.ReviewedNative."+n
AUDIT="SDIRK8CleanOpeningActualBlowupAudit"
NAMES=["ValuationBivariateWeightedCenter","SDIRK8CleanOpeningCenterCharts",
 "SDIRK8CleanOpeningActualCenterRatio","ValuationBivariateInitialForm",
 "SDIRK8CleanOpeningActualCenterInitial",AUDIT]
REQUIRED={"ANCESTOR-LOCK.json","COMPILE-ORDER","NEW-ARTIFACTS","AXIOMS.out","AUDIT-EXPECTATIONS",
 "REJECTED-ATTEMPTS.json","README.md","replay.py"}|{"lean/"+n+".lean" for n in NAMES}
def h(p):
 with p.open("rb") as f:return file_digest(f,"sha256").hexdigest()
def sha(b):return sha256(b).hexdigest()
def rows(b):return [(v,k) for v,k in (l.split(maxsplit=1) for l in b.decode().splitlines())]
def load(p,n):
 sys.dont_write_bytecode=True
 s=importlib.util.spec_from_file_location(n,p);m=importlib.util.module_from_spec(s);s.loader.exec_module(m);return m
def verify_audit(data,lock):
 assert sha(data)==lock["audit_sha256"]
 pat=re.compile(rb"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*")
 seen=[];pos=0
 while pos<len(data):
  m=pat.match(data,pos);assert m,(pos,data)
  a=[] if m[2] is None else sorted(x.strip().decode() for x in m[2].split(b",") if x.strip())
  assert set(a)<={"propext","Classical.choice","Quot.sound"}
  seen.append([m[1].decode(),a]);pos=m.end()
 assert seen==lock["audit_names"] and len(seen)==17 and len({n for n,_ in seen})==17
 assert sum(bool(a) for _,a in seen)==lock["audit_dependency_lines"]
 assert sum(not a for _,a in seen)==lock["audit_axiom_free_lines"]
 return seen
def prepare(a,files):
 manifest=rows(files["SHA256SUMS"])
 assert len(manifest)==len(REQUIRED) and {k for _,k in manifest}==REQUIRED
 for v,k in manifest:assert sha(files[k])==v,k
 lock=json.loads(files["ANCESTOR-LOCK.json"])
 assert h(a.lean)==lock["lean_executable_sha256"] and sha(files["COMPILE-ORDER"])==lock["compile_order_sha256"]
 par=lock["foundation_parent"];base=a.parent_root or a.repo/"ai-generated/research";q=base/par["packet"]
 assert h(q/"SHA256SUMS")==par["manifest_sha256"] and h(q/"replay.py")==par["replay_sha256"]
 assert h(q/"ANCESTOR-LOCK.json")==par["lock_sha256"] and h(q/"NEW-ARTIFACTS")==par["artifact_index_sha256"]
 assert subprocess.check_output(["git","-C",str(a.repo),"show",f"{par['publication_revision']}:ai-generated/research/{par['packet']}/SHA256SUMS"])==(q/"SHA256SUMS").read_bytes()
 f=load(q/"replay.py","foundation")
 pf={k:(q/k).read_bytes() for k in f.REQUIRED|{"SHA256SUMS"}}
 p,fl,libs,_,_,result,engine=f.prepare(a,pf)
 assert fl["result_sha256"]==par["result_sha256"]
 old={k:v for k,v in result.items() if not k.startswith(N(f.AUDIT).replace(".","/")+".")}
 assert len(old)==lock["ancestor_artifacts"]==8315 and p.agg(old)==lock["ancestor_sha256"]
 def locate(k,v):
  cs=[(q/k).resolve() for q in a.foundation_overlay if (q/k).is_file()]
  assert cs and all(h(g)==v for g in cs),(k,"missing/divergent foundation artifact")
  return cs[0]
 artifacts={k:locate(k,v) for k,v in old.items()}
 base_names={k[:-6].replace("/",".") for k in old if k.endswith(".olean")};assert len(base_names)==1663
 order=[];draft={};checked=set(base_names);stock_direct=set(fl["stock_direct_names"])
 for v,k in rows(files["COMPILE-ORDER"]):
  n=N(Path(k).stem);raw=files[k]
  assert n not in checked and sha(raw)==v
  assert all(x in checked for x in p.imports(raw) if p.project(x)),n
  stock_direct.update(x for x in p.imports(raw) if not p.project(x))
  checked.add(n);draft[n]=raw;order.append((n,raw))
 assert [n for n,_ in order]==[N(n) for n in NAMES] and len(order)==lock["compile_sources"]==6
 assert len(checked)==1669 and stock_direct==set(lock["stock_direct_names"])
 done=set()
 def visit(n):
  if n in base_names or n in done:return
  assert n in draft,n
  done.add(n)
  for d in p.imports(draft[n]):
   if p.project(d):visit(d)
 visit(N(AUDIT));assert done==set(draft)
 assert stock_direct|set(lock["stock_required_olean_pins"])==set(lock["stock_module_names"])
 stock={}
 for n in lock["stock_module_names"]:
  stem=n.replace(".","/");roots=[r for r in [a.lean.resolve().parent.parent/"lib/lean",*libs] if (r/(stem+".olean")).is_file()]
  assert roots,n;fam=[{e:h(r/(stem+e)) for e in p.EXTS if (r/(stem+e)).is_file()} for r in roots]
  assert all(x==fam[0] for x in fam),n;stock[n]=fam[0]
  if n in lock["stock_required_olean_pins"]:assert stock[n][".olean"]==lock["stock_required_olean_pins"][n]
 assert len(stock)==lock["stock_families"]==67 and p.object_sha(stock)==lock["stock_sha256"]
 rejects=json.loads(files["REJECTED-ATTEMPTS.json"])
 assert sha(files["REJECTED-ATTEMPTS.json"])==lock["rejected_attempts_sha256"]
 assert len(rejects)==2
 for r in rejects:
  s=files[r["accepted_path"]].decode();i=r["prefix_chars"];n=r["new_block"]
  assert r["status"]=="error_rejected" and sha(s.encode())==r["accepted_source_sha256"]
  assert s[i:i+len(n)]==n
  oldsrc=s[:i]+r["old_block"]+s[i+len(n):]
  assert sha(oldsrc.encode())==r["rejected_source_sha256"]
  assert sha(r["diagnostic_utf8"].encode())==r["diagnostic_sha256"] and "error" in r["diagnostic_utf8"]
 new={k:v for v,k in rows(files["NEW-ARTIFACTS"])}
 assert set(new)=={n.replace(".","/")+e for n in draft for e in p.EXTS}
 assert len(new)==lock["new_artifacts"]==30 and p.agg(new)==lock["new_sha256"]
 assert not set(new)&set(old)
 before={**old,**{k:v for k,v in new.items() if not k.startswith(N(AUDIT).replace(".","/")+".")}}
 assert len(before)==8340 and p.agg(before)==lock["before_audit_sha256"]
 out={**old,**new};assert len(out)==lock["result_artifacts"]==8345 and p.agg(out)==lock["result_sha256"]
 verify_audit(files["AXIOMS.out"],lock)
 assert files["AUDIT-EXPECTATIONS"].decode()==f"{AUDIT} {lock['audit_dependency_lines']} {lock['audit_sha256']}\n"
 assert sha(engine)==lock["engine_sha256"]==fl["engine_sha256"]
 print("PASS exact 8315 foundation proof artifacts, 67 stock families, 6 source leaves and 30 new pins")
 print("PASS exact 8345 expected result, 17-name standard-only audit")
 return p,lock,libs,artifacts,order,out,engine
def main():
 ap=argparse.ArgumentParser(description=__doc__)
 for n in ("repo","lean","library-root"):ap.add_argument("--"+n,type=Path,required=True)
 ap.add_argument("--parent-root",type=Path)
 for n in ("actual-s-overlay","literal-overlay","foundation-overlay"):ap.add_argument("--"+n,type=Path,action="append",required=True)
 ap.add_argument("--output",type=Path);ap.add_argument("--verify-only",action="store_true")
 a=ap.parse_args()
 files={k:(P/k).read_bytes() for k in REQUIRED|{"SHA256SUMS"}}
 p,lock,libs,arts,order,result,engine=prepare(a,files)
 if a.verify_only:
  assert a.output is None;return
 assert a.output is not None and not a.output.exists()
 for e in Path("/proc").glob("[0-9]*/cmdline"):
  try:argv=e.read_bytes().split(b"\0")
  except (FileNotFoundError,PermissionError,ProcessLookupError):continue
  assert not argv or argv[0]!=os.fsencode(str(a.lean.resolve())),("existing Lean process",e)
 ns={"__name__":"_pinned_engine","__file__":__file__}
 exec(compile(engine,"pinned scalar-normalization replay","exec"),ns);ns["P"]=P
 def report(*args,**kw):
  if args!=("PASS: four fresh modules and both exact standard-only audits",):print(*args,**kw)
 ns["print"]=report
 with tempfile.TemporaryDirectory(prefix="actual-center-blowup-") as td:
  src=[]
  for n,b in order:
   f=Path(td)/(n.rsplit(".",1)[-1]+".lean");assert not f.exists();f.write_bytes(b);src.append(f)
  ns["build"](a.lean.resolve(),a.output.resolve(),libs,arts,src)
 for k,v in result.items():assert h(a.output/k)==v,k
 ax=(a.output/(AUDIT+".log")).read_bytes();assert ax==files["AXIOMS.out"]
 verify_audit(ax,lock)
 print("PASS exact 8345-object result and 17-name actual blowup audit")
if __name__=="__main__":main()
