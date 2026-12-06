#!/usr/bin/env python3
"""Exact valuation-foundation delta over the public actual-S and literal seals."""
import argparse,importlib.util,json,os,re,subprocess,sys,tempfile
from hashlib import file_digest,sha256
from pathlib import Path
P=Path(__file__).resolve().parent
N=lambda n:"RKCert.ReviewedNative."+n
AUDIT="SDIRK8CleanOpeningValuationFoundationJoinedAudit"
REQUIRED={"ANCESTOR-LOCK.json","COMPILE-ORDER","NEW-ARTIFACTS","AUDIT-EXPECTATIONS","AXIOMS.out","README.md","replay.py","REJECTED-READ-ATTEMPT.json",
 "lean/SDIRK8ClockTensorReadCore.lean","lean/SDIRK8CleanOpeningArchiveInfinityClock.lean",
 "lean/SDIRK8CleanOpeningArchiveInfinityTop.lean","lean/SDIRK8CleanOpeningActualInfinityCenters.lean",
 "lean/SDIRK8CleanOpeningQuadraticPlace.lean","lean/SDIRK8CleanOpeningActualCenterRead.lean",
 "lean/SDIRK8CleanOpeningActualOrientedCenters.lean","lean/"+AUDIT+".lean"}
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
 assert seen==lock["audit_names"] and len(seen)==21 and len({n for n,_ in seen})==21
 assert sum(bool(a) for _,a in seen)==lock["audit_dependency_lines"]
 assert sum(not a for _,a in seen)==lock["audit_axiom_free_lines"]
 return seen

def prepare(a,files):
 manifest=rows(files["SHA256SUMS"])
 assert len(manifest)==len(REQUIRED) and {k for _,k in manifest}==REQUIRED
 for v,k in manifest:assert sha(files[k])==v,k
 lock=json.loads(files["ANCESTOR-LOCK.json"]);commit=lock["historical_source_revision"]
 assert h(a.lean)==lock["lean_executable_sha256"] and sha(files["COMPILE-ORDER"])==lock["compile_order_sha256"]
 parent_root=a.parent_root or a.repo/"ai-generated/research"
 al=lock["actual_s_parent"];sd=parent_root/al["packet"]
 assert h(sd/"SHA256SUMS")==al["manifest_sha256"] and h(sd/"ANCESTOR-LOCK.json")==al["lock_sha256"]
 assert h(sd/"replay.py")==al["replay_sha256"] and h(sd/"COMPILE-ORDER")==al["compile_order_sha256"]
 assert h(sd/"NEW-ARTIFACTS")==al["artifact_index_sha256"]
 assert subprocess.check_output(["git","-C",str(a.repo),"show",f"{al['publication_revision']}:ai-generated/research/{al['packet']}/SHA256SUMS"])==(sd/"SHA256SUMS").read_bytes()
 s=load(sd/"replay.py","actual_s")
 afiles={k:(sd/k).read_bytes() for k in s.REQUIRED|{"SHA256SUMS"}}
 sa=argparse.Namespace(repo=a.repo,lean=a.lean,library_root=a.library_root,ancestor=a.actual_s_overlay,
  **{label+"_seal":parent_root/packet["packet"] for label,packet in json.loads(afiles["ANCESTOR-LOCK.json"])["sealed_public_parents"].items()})
 p,sl,libs,_,_,sresult,engine=s.prepare(sa,afiles)
 assert sl["public_parent"]==commit and sl["result_object_sha256"]==al["result_object_sha256"]
 old={k:v for k,v in sresult.items() if not k.startswith(N(s.AUDIT).replace(".","/")+".")}
 assert len(old)==8170 and p.agg(old)==al["proof_object_sha256"]
 def locate(k,v,roots):
  cs=[(q/k).resolve() for q in roots if (q/k).is_file()]
  assert cs and all(h(f)==v for f in cs),(k,"missing or divergent accepted family")
  return cs[0]
 artifacts={k:locate(k,v,a.actual_s_overlay) for k,v in old.items()}
 base_modules={k[:-6].replace("/",".") for k in old if k.endswith(".olean")}
 assert len(base_modules)==1634
 literal={};lit_pins={}
 for pn,pl in lock["literal_parents"].items():
  q=parent_root/pn
  assert h(q/"SHA256SUMS")==pl["manifest_sha256"]
  assert h(q/"COMPILE-ORDER")==pl["compile_order_sha256"] and h(q/pl["artifact_index"])==pl["artifact_index_sha256"]
  assert subprocess.check_output(["git","-C",str(a.repo),"show",f"{pl['publication_revision']}:ai-generated/research/{pn}/SHA256SUMS"])==(q/"SHA256SUMS").read_bytes()
  pins={k:v for v,k in rows((q/pl["artifact_index"]).read_bytes())}
  wanted={n:d["source_sha256"] for n,d in lock["literal_modules"].items() if d["parent"]==pn}
  for v,k in rows((q/"COMPILE-ORDER").read_bytes()):
   f=(q/k).resolve();n=N(f.stem)
   if n not in wanted:continue
   assert n not in literal and n not in base_modules and v==wanted.pop(n)==h(f),n
   literal[n]=f.read_bytes()
   for e in p.EXTS:
    path=n.replace(".","/")+e
    assert path not in old and path not in lit_pins
    vv=pins[path];lit_pins[path]=vv;artifacts[path]=locate(path,vv,a.literal_overlay)
  assert not wanted
 assert set(literal)==set(lock["literal_modules"]) and len(literal)==14 and len(lit_pins)==70
 assert p.agg(lit_pins)==lock["literal_artifact_sha256"]
 old.update(lit_pins)
 assert len(old)==lock["ancestor_artifacts"]==8240 and p.agg(old)==lock["ancestor_sha256"]
 def blob(k):return subprocess.check_output(["git","-C",str(a.repo),"show",f"{commit}:{k}"])
 order=[];drafts={};hist={};loc=set()
 for line in files["COMPILE-ORDER"].decode().splitlines():
  pin,kind,k,n=line.split("\t");assert n not in drafts and n not in base_modules and n not in literal
  assert n==N(Path(k).stem)
  if kind=="local":
   raw=files[k];loc.add(n)
  else:
   assert kind=="historical" and k.startswith("ai-generated/research/")
   raw=blob(k);hist[k]=pin
  assert sha(raw)==pin,n;drafts[n]=raw;order.append((n,raw))
 assert len(order)==lock["compile_sources"]==16 and order[-1][0]==N(AUDIT)
 assert set(loc)==set(lock["local_new_modules"]) and len(loc)==8 and len(hist)==8
 assert p.agg(hist)==lock["historical_build_source_sha256"]
 rejection=json.loads(files["REJECTED-READ-ATTEMPT.json"])
 assert sha(files["REJECTED-READ-ATTEMPT.json"])==lock["rejected_reader_receipt_sha256"]
 reader=N("SDIRK8CleanOpeningActualCenterRead");fixed=drafts[reader]
 assert rejection["status"]=="exit_zero_but_rejected_for_lint_warnings" and rejection["module"]==reader
 assert fixed.count(b"]; rfl")==1 and sha(fixed)==rejection["accepted_source_sha256"]
 assert sha(fixed.replace(b"]; rfl",b"] <;> rfl"))==rejection["rejected_source_sha256"]
 assert sha(rejection["diagnostic_utf8"].encode())==rejection["diagnostic_sha256"]
 assert "warning:" in rejection["diagnostic_utf8"] and "error:" not in rejection["diagnostic_utf8"]
 # Only the new-to-this-graph leaves need to be traversed. The actual-S
 # parent has already supplied the byte-pinned historical closure.
 done=set();stack=set();literal_seen=set();base_seen=set();stock_direct=set(sl["stock_direct_names"])
 def visit(n):
  if n in base_modules:base_seen.add(n);return
  if n in done:return
  assert n not in stack and n in literal|drafts,n;stack.add(n)
  raw=literal[n] if n in literal else drafts[n]
  for dep in p.imports(raw):
   if p.project(dep):visit(dep)
   else:stock_direct.add(dep)
  stack.remove(n);done.add(n)
  if n in literal:literal_seen.add(n)
 visit(N(AUDIT))
 assert done==set(literal)|set(drafts) and literal_seen==set(literal)
 assert N("SDIRK8CleanOpeningActualTensorZero") in base_seen
 assert len(done|base_modules)==lock["project_closure_sources_including_audit"]==1664
 assert stock_direct==set(lock["stock_direct_names"])
 checked=base_modules|set(literal)
 # The literal parent graph cannot depend on a newly rebuilt module.
 for raw in literal.values():assert all(d in checked for d in p.imports(raw) if p.project(d))
 for n,raw in order:
  assert all(d in checked for d in p.imports(raw) if p.project(d)),n;checked.add(n)
 assert len(checked)==1664
 assert stock_direct|set(lock["stock_required_olean_pins"])==set(lock["stock_module_names"])
 stock={}
 for n in lock["stock_module_names"]:
  stem=n.replace(".","/");roots=[q for q in [a.lean.resolve().parent.parent/"lib/lean",*libs] if (q/(stem+".olean")).is_file()]
  assert roots,n;fam=[{e:h(q/(stem+e)) for e in p.EXTS if (q/(stem+e)).is_file()} for q in roots]
  assert all(f==fam[0] for f in fam),n;stock[n]=fam[0]
  if n in lock["stock_required_olean_pins"]:assert stock[n][".olean"]==lock["stock_required_olean_pins"][n]
 assert len(stock)==lock["stock_families"]==63 and p.object_sha(stock)==lock["stock_sha256"]
 new={k:v for v,k in rows(files["NEW-ARTIFACTS"])}
 assert set(new)=={n.replace(".","/")+e for n in drafts for e in p.EXTS}
 assert len(new)==lock["new_artifacts"]==80 and p.agg(new)==lock["new_sha256"] and not set(new)&set(old)
 accepted={e:new[reader.replace(".","/")+e] for e in p.EXTS}
 assert accepted==rejection["accepted_family"] and accepted!=rejection["rejected_family"]
 assert accepted[".olean.private"]!=rejection["rejected_family"][".olean.private"]
 assert accepted[".olean.server"]!=rejection["rejected_family"][".olean.server"]
 assert p.agg({**old,**{k:v for k,v in new.items() if not k.startswith(N(AUDIT).replace(".","/")+".")}})==lock["before_audit_object_sha256"]
 result={**old,**new};assert len(result)==lock["result_artifacts"]==8320 and p.agg(result)==lock["result_sha256"]
 verify_audit(files["AXIOMS.out"],lock)
 assert files["AUDIT-EXPECTATIONS"].decode()==f"{AUDIT} {lock['audit_dependency_lines']} {lock['audit_sha256']}\n"
 assert sha(engine)==lock["engine_sha256"]==sl["engine_sha256"]
 print("PASS 1634 exact actual-S modules, 14 literal/generic parents, 8240 ancestor artifacts, 63 stock families and 16 pinned builds")
 print("PASS 80 new exact artifact pins, 8320 expected result, 21-name standard-only audit")
 return p,lock,libs,artifacts,order,result,engine

def main():
 ap=argparse.ArgumentParser(description=__doc__)
 for n in ("repo","lean","library-root"):ap.add_argument("--"+n,type=Path,required=True)
 ap.add_argument("--parent-root",type=Path)
 for n in ("actual-s-overlay","literal-overlay"):ap.add_argument("--"+n,type=Path,action="append",required=True)
 ap.add_argument("--output",type=Path);ap.add_argument("--verify-only",action="store_true")
 a=ap.parse_args()
 files={k:(P/k).read_bytes() for k in REQUIRED|{"SHA256SUMS"}}
 p,lock,libs,artifacts,order,result,engine=prepare(a,files)
 if a.verify_only:
  assert a.output is None;return
 assert a.output is not None and not a.output.exists()
 for entry in Path("/proc").glob("[0-9]*/cmdline"):
  try:argv=entry.read_bytes().split(b"\x00")
  except (FileNotFoundError,PermissionError,ProcessLookupError):continue
  assert not argv or argv[0]!=os.fsencode(str(a.lean.resolve())),("existing Lean process",entry)
 ns={"__name__":"_pinned_engine","__file__":__file__}
 exec(compile(engine,"pinned scalar-normalization replay","exec"),ns);ns["P"]=P
 def report(*args,**kw):
  if args!=("PASS: four fresh modules and both exact standard-only audits",):print(*args,**kw)
 ns["print"]=report
 with tempfile.TemporaryDirectory(prefix="actual-valuation-foundation-") as td:
  sources=[]
  for n,raw in order:
   f=Path(td)/(n.rsplit(".",1)[-1]+".lean")
   assert not f.exists();f.write_bytes(raw);sources.append(f)
  ns["build"](a.lean.resolve(),a.output.resolve(),libs,artifacts,sources)
 for k,v in result.items():assert h(a.output/k)==v,k
 ax=(a.output/(AUDIT+".log")).read_bytes();assert ax==files["AXIOMS.out"]
 verify_audit(ax,lock)
 print("PASS exact 8320-object result and 21-name standard-only valuation foundation")
if __name__=="__main__":main()
