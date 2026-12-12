#!/usr/bin/env python3
"""Bounded p3/p4 residue push and pair-table literals, never an incidence replay."""
from hashlib import sha256
from pathlib import Path
from types import ModuleType
import json
import sys

D = "ai-generated/lean/RKCert/ReviewedNative"
S = "SDIRK8CleanOpeningArchive"
C = S+"VerticalCenter1I38"
BASE = "ai-generated/research/sdirk8-center-one-i38-exact-witness/d-residue-replay"
SRC = "e5dbcc6d979c8c31ba0a4d448319c297cd58b02612604277f92a16609c62d1eb"
PREV = "fa7e93e6de59bc8bd51f1d186446fcf7860046b0832db48e3ea7e1c0563d6c02"
PINS = {
    C+"ResidueReplayData.lean":"3116750b82cfe10a67ee5638e7a8774834d444c096756a5e22aae087f5856383",
    C+"ResidueHeadWordRead.lean":"d3d5e69508b1a37129a068109742e0118b69917232946dadbb441858085619cd",
    S+"ExteriorMiddleScale.lean":"164e9ff09d5e9dd2fa82f89c76cbd48472c5043bfd7e9e5dc3d1992b8276ebf0",
    S+"HistoricalClockSlots.lean":"0a04542863e968990634f9b6ef84c55f36397f4e701c27c46376ac89860f0be6",
    S+"HistoricalMomentTables.lean":"0303b6972eb3a036c9a71a0de67df941563b67d51c45d98b44fb7a55bc17bcf8",
}
CAP = {"mul":3600,"bits":22,"width":3,"p3_push":6,"p4_push":36,"tables":24,"output":16384}
LEAF = C+"ResidueDeckPushData"
NS = "RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical"


def need(ok,why):
    if not ok:
        raise ValueError(why)


def pin(path,h,max_bytes):
    need(path.is_file() and path.stat().st_size<=max_bytes,f"{path.name}: size")
    b=path.read_bytes()
    need(sha256(b).hexdigest()==h,f"{path.name}: SHA256")
    return b


def setup(root):
    for p,h in PINS.items():
        pin(root/D/p,h,65536)
    p=root/BASE/"center-one-d-residue-replay.py"
    src=pin(p,SRC,32768)
    report=json.loads(pin(root/BASE/"receipt.json",PREV,16384))
    need(report["lean_sha256"]==PINS[C+"ResidueReplayData.lean"] and report["field"]==1031
         and report["opening"]==559 and report["monic_cubic"]==[849,677,798,1],"prior replay")
    m=ModuleType("i38_short_deck_model")
    m.__file__=str(p)
    exec(compile(src,str(p),"exec"),m.__dict__)
    need(m.COUNT["model_mul"]==0 and m.COUNT["digits"]==0,"no earlier evaluator")
    m.LIMIT["model_mul"]=CAP["mul"]
    m.LIMIT["scalar_bits"]=CAP["bits"]
    return m,report


def slot(m,x):
    need(type(x) is list and len(x)==3 and all(type(t) is int and 0<=t<m.P for t in x),"canonical slot")
    return m.A(x)


def direct_entry(m,g,kind,f,p):
    # Independent raw paired contraction; the staged path shares a push instead.
    return sum((f[i]*p[j]*m.kernel(g,kind,i,j) for i in range(4) for j in range(4)),g.const(0))


def p3_read(m,g,u,v,q0,q1,q2):
    f=m.forms(g,u,q0,q1)[0]
    r=m.forms(g,v,q0,q2)
    need(all(not r[j][k].s[0] for j in (0,1) for k in (0,3)),"exact rear-center support")
    pushes,tables=[],[]
    for kind in range(3):
        z=tuple(m.dot(g,f,tuple(m.kernel(g,kind,i,j) for i in range(4))) for j in (1,2))
        a=tuple(m.dot(g,(p[1],p[2]),z) for p in r)
        need(all(x.s==direct_entry(m,g,kind,f,p).s for x,p in zip(a,r,strict=True)),
             "scalar p3 independent contraction")
        pushes.append(tuple(s.s[0] for s in z))
        tables.append(tuple(s.s[0] for s in a))
    return pushes,tables


def p4_read(m,g,u,v,q0,q1):
    f=m.forms(g,u,q0,q1)
    r=m.forms(g,v,q0,g.const(0))[0]
    pushes,tables=[],[]
    for kind in range(3):
        z=tuple(m.dot(g,r,tuple(m.kernel(g,kind,i,j) for j in range(4))) for i in range(4))
        a=tuple(m.dot(g,p,z) for p in f)
        need(all(x.s==direct_entry(m,g,kind,p,r).s for x,p in zip(a,f,strict=True)),
             "width-three p4 independent contraction")
        pushes.append(z)
        tables.append(a)
    return pushes,tables


def lean_array(m,x):
    return "[\n  "+",\n  ".join(m.lean_list(z) for z in x)+"]"


def main():
    need(len(sys.argv)==3,"usage: replay.py <pinned checkout> <absent output>")
    repo,out=map(Path,sys.argv[1:])
    need(repo.is_dir() and not out.exists() and not out.is_symlink(),"fresh output")
    need(not out.resolve().is_relative_to(repo.resolve()),"output outside checkout")
    m,r=setup(repo)
    a=slot(m,r["G"][0])
    d=slot(m,r["D"])
    g=m.J(tuple(slot(m,h) for h in r["G"][:3]))
    need(a==m.A((0,876,0)),"scaled diagonal")
    v=m.J((m.AI(1),d*d,m.AI(0)))
    q0,q1,q2=(m.J(tuple(slot(m,h) for h in q)) for q in r["Q"])
    need(tuple(len(t.s) for t in (q0,q1,q2))==(3,3,1),"exact q widths")
    g0=g.cut(1)
    a3,t3=p3_read(m,g0,g0.const(559),g0.const(1),q0.cut(1),q1.cut(1),q2)
    a4,t4=p4_read(m,g,g.const(559),v,q0,q1)
    (b0,b1),(k0,k1),(t0,t1)=t3
    p3=(t0*k1-t1*k0,t0*b1-t1*b0)
    (b0,b1),(k0,k1),(t0,t1)=t4
    p4=(t0*k1-t1*k0,t0*b1-t1*b0)
    need(tuple(slot(m,v) for v in r["deck"][3])==p3,"slot3 signed pair")
    need(tuple(slot(m,v) for v in r["deck"][4])==tuple(p.s[2] for p in p4),"slot4 degree-two pair")
    need(all(not x for p in p4 for x in p.s[:2]),"slot4 structurally paid zeros")
    need(sum(map(len,a3))==CAP["p3_push"],"six p3 push slots")
    need(sum(len(j.s) for k in a4 for j in k)==CAP["p4_push"],"36 p4 push slots")
    need(sum(map(len,t3))+sum(len(j.s) for k in t4 for j in k)==CAP["tables"],"24 table slots")
    code=("module\n\npublic import RKCert.ReviewedNative."+C+"ResidueReplayData\n\n"+
          "@[expose] public section\n\n"+
          "/-! Small scalar/three-slot push and table data only. No physical identity. -/\n"+
          f"namespace {NS}\n\n")
    defs=(("P3Push","List (List I38ResidueTriple)",a3),
          ("P3Table","List (List I38ResidueTriple)",t3),
          ("P4Push","List (List (List I38ResidueTriple))",a4),
          ("P4Table","List (List (List I38ResidueTriple))",t4))
    for tag,kind,data in defs:
        code+=f"def i38Residue{tag} : {kind} := "+lean_array(m,data)+"\n\n"
    lean=(code+f"end {NS}\n").encode()
    order=f"{sha256(lean).hexdigest()}  {D}/{LEAF}.lean\n".encode()
    result={"scope":"p3 constant / p4 degree-two only; shared pushes and exact independent entries",
            "source_sha256":sha256(Path(__file__).read_bytes()).hexdigest(),"prior_generator_sha256":SRC,
            "prior_receipt_sha256":PREV,"source_pins":PINS,"kernels":["mass","clock","strict"],
            "active_p3_rear_indices":[1,2],"p3_push":m.json_data(a3),"p3_table":m.json_data(t3),
            "p4_push":m.json_data(a4),"p4_table":m.json_data(t4),"p3_pair":m.json_data(p3),
            "p4_coeff2":m.json_data(tuple(p.s[2] for p in p4)),
            "caps":CAP,"counts":m.COUNT,"lean_sha256":sha256(lean).hexdigest(),
            "order_sha256":sha256(order).hexdigest()}
    receipt=(json.dumps(result,indent=2,sort_keys=True)+"\n").encode()
    need(len(receipt)<=CAP["output"] and len(lean)<=CAP["output"],"output cap")
    out.mkdir()
    (out/"receipt.json").write_bytes(receipt)
    (out/(LEAF+".lean")).write_bytes(lean)
    (out/"order.sha256").write_bytes(order)
    print("p3 scalar and p4 third slot matched through bounded pushes; receipt "+sha256(receipt).hexdigest())


if __name__=="__main__":
    main()
