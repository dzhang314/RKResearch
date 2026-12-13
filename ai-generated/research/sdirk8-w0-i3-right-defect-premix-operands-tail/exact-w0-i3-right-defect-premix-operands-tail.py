#!/usr/bin/env python3
"""Only the fourteen unpaid width-16 operands of the actual W0 defect premix."""
import argparse
import ast
import hashlib
import json
import os
from pathlib import Path
import re

PRE = "ai-generated/lean/RKCert/ReviewedNative/"
NS = "SDIRK8CleanOpeningArchiveNearZeroQuadratic"
RPRE = "ai-generated/research/sdirk8-w0-i3-right-defect-premix-"
MIX = RPRE+"mixj-one/exact-w0-i3-right-defect-premix-mixj-one.py"
HT = RPRE+"ht-one/exact-w0-i3-right-defect-premix-ht-one.py"
SEL = "w0-right-defect-premix-operands-tail"
EXTRA_PINS = {
    "ai-generated/research/sdirk8-w0-i3-right-defect-premix-ht-one/exact-w0-i3-right-defect-premix-ht-one.py": "999b55d375048ac84dc92fe0d0d1f9a40929e07b30364cac8c60da557add25e9",
    "ai-generated/research/sdirk8-w0-i3-right-defect-premix-mixj-one/exact-w0-i3-right-defect-premix-mixj-one.py": "bc393bba3db123e37115ecb722cb827bfdc44878344f378da9f9b033735c3fdd",
    "ai-generated/research/sdirk8-w0-i3-right-defect-premix-ht-one/ORDER.sha256": "147cf0318054feb5c26cde9efc2bb9e4a9d8b8d2005faebc2354da5f95f62fac",
    "ai-generated/research/sdirk8-w0-i3-right-defect-premix-ht-one/receipt.json": "9c0a330f6b73ab7e09bd0ecf745fb6962f7c5aa83b4f008de8f298f9328a30ac",
    "ai-generated/research/sdirk8-w0-i3-right-defect-premix-mixj-one/ORDER.sha256": "bb8f66353a51b447089a15aa2d7334c0eb7962cb6e38da02c230fd51e180b80c",
    "ai-generated/research/sdirk8-w0-i3-right-defect-premix-mixj-one/receipt.json": "d3ad517a8979000f34b6c9b5355c1b57e28112378b77dae329e80f9784f6cad9",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightDefectPremixHTOneChecked.lean": "1170be4af466d108b6ec9c0a51e3993c25abcc14179b556beca78752cfd82eba",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightDefectPremixHTOneData.lean": "44a45347d1cdfad957c4b150391d32e058f53cacd6dce7dda5fe8d1fea2a3621",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightDefectPremixMixJOneChecked.lean": "6cabcd14bc7d8b5633d5716a014ded69bc15dc0f99f08c27257c5ca7a40b18f6",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightDefectPremixMixJOneData.lean": "db9b4f6cc999c247a067ea0b52f8c62588f9988da3dc36009fc7e27afb8088dd"
}
N = 16
Z = (0,0,0,0)
ALL = (0,1,2,3)
NO1 = (0,2,3)
KEEP = (NO1,NO1,ALL,ALL)
TARGETS = tuple((i,j) for i,ks in enumerate(KEEP) for j in ks)
HOP = ((-8,-3,3),(10,5,2),(2,-4,1),(-4,2,0))
PAID = ((0,"HTOne",HT,3028,53),(1,"MixJOne",MIX,6859,68))
BASE_NAMES = ("PRE","NS","C2","LEFT","N","Z","CLOCK","HEAD","PINS")
BASE_DEFS = ("path","helpers","source_guards","ingress","scale","plus","minus",
             "sh","lin","amplitudes","direct_rows","push")
BLOCKED = {"main","emit","direct","independent","selected_product","pulled_weights"}
CAPS = {"scalar_products":30611,"scalar_bits":1088,"exact_divisions":68,"packed_products":0,
        "input_file_bytes":131072,"input_bytes":262144,"data_bytes":65536,"output_bytes":81920}
OBS = {"scalar_products":0,"scalar_bits":0,"exact_divisions":0,"packed_products":0}
LEDGER = {"ingress":235,"amplitudes":704,"direct_strict":1792,"direct_frozen":776,
          "direct_h_dots":986,"direct_clock_head":1800,"direct_q_products":7866,
          "independent_strict_weights":160,"independent_frozen_weights":80,
          "independent_strict_dots":4944,"independent_frozen_dots":3402,
          "independent_q_products":7866}


def need(ok,msg):
    if not ok:
        raise SystemExit(msg)


def sha(b):
    return hashlib.sha256(b).hexdigest()


def check(x):
    n=abs(x).bit_length()
    need(n<=CAPS["scalar_bits"],"signed register cap")
    OBS["scalar_bits"]=max(OBS["scalar_bits"],n)
    return x


def mul(a,b):
    OBS["scalar_products"]+=1
    need(OBS["scalar_products"]<=CAPS["scalar_products"],"product cap")
    return check(a*b)


def div_exact(a,b):
    OBS["exact_divisions"]+=1
    need(b>0 and OBS["exact_divisions"]<=CAPS["exact_divisions"],"exact division cap")
    q,r=divmod(a,b)
    need(r==0,"original denominator mismatch")
    return check(q)


def pin(root,name,expected):
    f=root/name
    need(f.is_file() and not f.is_symlink() and f.resolve()==f
         and f.stat().st_size<=CAPS["input_file_bytes"],"immutable source "+name)
    b=f.read_bytes()
    need(len(b)<=CAPS["input_file_bytes"] and sha(b)==expected,"source digest "+name)
    return b


def base_helpers(b):
    t=ast.parse(b,filename=MIX)
    boot={f.targets[0].id:ast.literal_eval(f.value)
          for f in t.body if isinstance(f,ast.Assign) and len(f.targets)==1
          and isinstance(f.targets[0],ast.Name) and f.targets[0].id in BASE_NAMES}
    need(tuple(boot)==BASE_NAMES[:4]+("PINS",)+BASE_NAMES[4:-1]
         and (boot["PRE"],boot["NS"],boot["N"],boot["Z"])==(PRE,NS,N,Z),"base constants and name order")
    need(boot["CLOCK"]==((0,0,0),(8,3,2),(-4,-4,1),(-12,6,0))
         and boot["HEAD"]==((8,3,2),(-2,-2,1),(-4,2,0),(0,0,0)),"actual fixed covectors")
    common=boot.pop("PINS")
    need(len(common)==19 and len(EXTRA_PINS)==10 and not common.keys() & EXTRA_PINS.keys(),
         "common/extra pin sets")
    defs=[f for f in t.body if isinstance(f,ast.FunctionDef) and f.name in BASE_DEFS]
    need(tuple(f.name for f in defs)==BASE_DEFS
         and all(not f.decorator_list and not f.args.defaults and not f.args.kwonlyargs for f in defs)
         and not any(isinstance(v,ast.Name) and v.id in BLOCKED for f in defs for v in ast.walk(f)),
         "shared construction only, no prior replay or top-level program")
    h={**boot,"ast":ast,"re":re,"need":need,"check":check,"mul":mul,"div_exact":div_exact,"OBS":OBS}
    exec(compile(ast.Module(body=defs,type_ignores=[]),MIX,"exec"),h)
    return h,{**common,**EXTRA_PINS}


def source_and_prior(raw,pins,h,g):
    for row,tag,driver,prod,divs in PAID:
        suffix=PRE+NS+"W0I3RightDefectPremix"+tag
        data=suffix+"Data.lean"
        checked=suffix+"Checked.lean"
        arc=driver.rsplit("/",1)[0]+"/"
        r=json.loads(raw[arc+"receipt.json"])
        need(raw[arc+"ORDER.sha256"]==(pins[data]+"  "+data+"\n").encode("ascii")
             and (r["status"],r["operand"],r["radical_limb"],r["retained"])==("PASS",row,1,N)
             and r["data_sha256"]==pins[data] and r["order_sha256"]==pins[arc+"ORDER.sha256"]
             and r["generator_sha256"]==pins[driver]
             and (r["observed"]["scalar_products"],r["observed"]["packed_products"],
                  r["observed"]["exact_divisions"])==(prod,0,divs)
             and f"quadraticI3DefectPremixOperands {row} 1" in raw[checked].decode("utf-8"),
             "prior certificate provenance")
    need(len(TARGETS)==14 and len(set(TARGETS))==14
         and set(TARGETS)|{(0,1),(1,1)}=={(i,j) for i in ALL for j in ALL}
         and not set(TARGETS)&{(0,1),(1,1)},"exact paid-complement schedule")
    s=raw[h["path"]("I3RightDefectConcreteCircuit")].decode("utf-8")
    before=g["before"]
    need(before(s,"def i3DEVHop (n : ℕ) (j : Fin 4) : QuadraticI3DefectExpr :=","def i3DEFixedWeight")==
         "letA:=i3DEAmpsn0letB:=i3DEAmpsn1letC:=i3DEAmpsn2(![i3DShift3(i3DScale(-1)A),"
         "i3DShift2(i3DSubAB),i3DShift1(i3DSubBC),C]:Fin4→QuadraticI3DefectExpr)j"
         and before(s,"def i3DEAct (marked : Bool) (i j : Fin 4) (p : QuadraticI3DefectExpr) : QuadraticI3DefectExpr :=",
                    "def i3DEStrict")==
         "letf:ℤ:=mass(i.val+j.val+2)lete:ℤ:=mass(i.val+j.val+1)"
         "ifmarkedtheni3DScale(((i.val+1:ℕ):ℤ)*f)pelsei3DSub(i3DScalefp)(i3DShift1(i3DScaleep))"
         and before(s,"def i3DEStrict (n : ℕ) (j : Fin 4) : QuadraticI3DefectExpr :=","def i3DEFrozen")==
         "i3DSum4(funi=>i3DEActfalseij(i3DEVHopni))","original strict signs, shifts, kernel")


def phase(label,expected,fn,*args):
    prior=OBS["scalar_products"]
    v=fn(*args)
    need(OBS["scalar_products"]-prior==LEDGER[label]==expected,"operation ledger "+label)
    return v


def ht_grades(a,minus):
    A,B,C=a
    return ([tuple(check(-x) for x in r) for r in A],minus(A,B),minus(B,C),C)


def strict_rows(g,m):
    out=[]
    for j in ALL:
        r=[list(Z) for _ in range(N)]
        for i,(k,a) in enumerate(zip((3,2,1,0),g)):
            f,e=m[i+j+2],m[i+j+1]
            for n,p in enumerate(a[:N-k]):
                for z,x in enumerate(p):
                    r[n+k][z]=check(r[n+k][z]+mul(f,x))
                    if n+k+1<N:
                        r[n+k+1][z]=check(r[n+k+1][z]-mul(e,x))
        out.append(r)
    return out


def omega(p,j):
    x,y,z,w=p
    if j==0:
        return check(-y-w)
    if j==1:
        return check(-mul(9,x)-z)
    if j==2:
        return check(y+mul(9,w))
    return check(x+z)


def h_dots(T,J,push):
    r={j:[0]*N for j in NO1}
    for p,(a,b,k) in zip(T,HOP):
        for i,v in enumerate(p[:N-k]):
            for j in NO1:
                r[j][i+k]=check(r[j][i+k]+mul(a,v[j])+mul(b,omega(v,j)))
    h=push(J,HOP)
    return r,{j:[v[j] for v in h] for j in ALL}


def dot_arms(T,J,push,cw,hw):
    return ((push(J,cw),push(J,hw)),(push(T,cw),push(T,hw)))


def raw_powers(js):
    need(js in (NO1,ALL),"unapproved reduced limb set")
    return (0,2,3,4,5,6) if js==NO1 else tuple(range(7))


def raw_degree_first(a,b,n,js):
    # Group j+k by the actual raw radical power before time convolution.
    powers=raw_powers(js)
    r={e:[0]*n for e in powers}
    for j in ALL:
        for k in ALL:
            if j+k not in powers:
                continue
            c=r[j+k]
            for s,u in enumerate(a[:n]):
                for t,v in enumerate(b[:n-s]):
                    c[s+t]=check(c[s+t]+mul(u[j],v[k]))
    o={j:[0]*n for j in js}
    for i in range(n):
        c={e:r[e][i] for e in powers}
        ten6=mul(10,c[6])
        o[0][i]=check(c[0]-c[4]-ten6)
        if 1 in js:
            o[1][i]=check(c[1]-c[5])
        o[2][i]=check(c[2]+mul(10,check(c[4]+ten6))-c[6])
        o[3][i]=check(c[3]+mul(10,c[5]))
    return o


def time_degree_first(a,b,n,js):
    # Independent ordering: accumulate a coefficient of t, then apply the
    # descending z^e -> 10*z^(e-2)-z^(e-4) reduction.
    powers=raw_powers(js)
    pairs=[(j,k,j+k) for j in ALL for k in ALL if j+k in powers]
    o={j:[] for j in js}
    for i in range(n):
        r=[0]*7
        for s in range(i+1):
            x,y=a[s],b[i-s]
            for j,k,e in pairs:
                r[e]=check(r[e]+mul(x[j],y[k]))
        for e in (6,5,4):
            r[e-2]=check(r[e-2]+mul(10,r[e]))
            if e!=5 or 1 in js:
                r[e-4]=check(r[e-4]-r[e])
        for j in js:
            o[j].append(r[j])
    return o


def mixtures(arms,q0,q1,product):
    out=[]
    for js,(cl,hd) in zip((NO1,ALL),arms):
        f=product(q0,cl,N,js)
        g=product(q1,hd,N-1,js)
        out.append({j:[check(a-b) for a,b in zip(f[j],[0]+g[j])] for j in js})
    return tuple(out)


def pull_weights(matrix,m,covs):
    base=(3,2,1,0) if matrix else (2,1,0)
    out=[]
    for ws,width in covs:
        r=[[[0,0] for _ in range(width)] for _ in base]
        for j,(v,w,s) in enumerate(ws):
            if not (v or w):
                continue
            if matrix:
                q=tuple(((s,m[i+j+2]),(s+1,-m[i+j+1])) for i in ALL)
            else:
                q=(((s,mul(-3,m[j+2])),),((s,mul(2,m[j+3])),),((s,m[j+4]),))
            for i,terms in enumerate(q):
                for k,a in terms:
                    r[i][k][0]=check(r[i][k][0]+mul(v,a))
                    r[i][k][1]=check(r[i][k][1]+mul(w,a))
        out.append(r)
    return tuple(out)


def push_pulled(a,base,weights,lift):
    out=tuple({j:[0]*N for j in js} for js in lift)
    for i,(g,p) in enumerate(zip(base,a)):
        for q,(x,y,z,w) in enumerate(p[:N-g]):
            v=(x,y,z,w)
            f=(check(-w-y),check(-z-mul(x,9)),check(mul(w,9)+y),check(z+x))
            for d,js in enumerate(lift):
                k=weights[d][i]
                for s,(c,b) in enumerate(k[:N-g-q]):
                    e=g+q+s
                    for j in js:
                        out[d][j][e]=check(out[d][j][e]+mul(c,v[j])+mul(b,f[j]))
    return out[0],tuple([tuple(d[k][j] for k in ALL) for j in range(N)] for d in out[1:])


def emit(r):
    rows=[]
    for i in ALL:
        ls=[]
        for j in ALL:
            if j==1 and i in (0,1):
                ls.append("quadraticW0I3RightDefectPremix"+PAID[i][1]+"Remainder")
            else:
                ls.append("["+",".join(map(hex,r[i][j]))+"]")
        rows.append("![\n    "+",\n    ".join(ls)+"]")
    merged=",\n    ".join(rows)
    return f"""module

public import RKCert.ReviewedNative.{NS}W0I3RightDefectPremixHTOneData
public import RKCert.ReviewedNative.{NS}W0I3RightDefectPremixMixJOneData

@[expose] public section

/-! Four operand banks; only fourteen fresh signed leaves.
The two previously paid limbs are references, not copied data. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

def quadraticW0I3RightDefectPremixOperandTapes : QuadraticI3DefectRowTapes :=
  ![{merged}]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
""".encode("utf-8")


def main():
    ap=argparse.ArgumentParser(allow_abbrev=False)
    for k in ("repo","out","selector"):
        ap.add_argument("--"+k,action="append",required=True)
    x=ap.parse_args()
    need(len(x.repo)==len(x.out)==1 and x.selector==[SEL],"one fixed operand-complement replay only")
    root,out=Path(x.repo[0]),Path(x.out[0])
    need(root.is_absolute() and root.is_dir() and root.resolve()==root,"canonical source root")
    need(out.is_absolute() and out.parent.is_dir() and out.parent.resolve()==out.parent
         and not out.is_relative_to(root) and not os.path.lexists(out),"absent isolated output")
    b=pin(root,MIX,EXTRA_PINS[MIX])
    h,pins=base_helpers(b)
    raw={k:(b if k==MIX else pin(root,k,v)) for k,v in pins.items()}
    ib=sum(len(v) for v in raw.values())
    need(len(pins)==29 and ib==241422 and ib<=CAPS["input_bytes"],"exact source count/bytes")
    g=h["helpers"](raw)
    source_and_prior(raw,pins,h,g)
    d,d2,d3,bank,q0,q1=h["ingress"](raw,g)
    m,mi=g["mass_routes"]()
    need(OBS["scalar_products"]==LEDGER["ingress"] and OBS["exact_divisions"]==68,"ingress")
    a=phase("amplitudes",704,h["amplitudes"],d,d2,d3,bank)
    Tgrade=ht_grades(a,h["minus"])
    T=phase("direct_strict",1792,strict_rows,Tgrade,m)
    J=phase("direct_frozen",776,h["direct_rows"],a,m)
    ht,hj=phase("direct_h_dots",986,h_dots,T,J,h["push"])
    cw,hw=h["CLOCK"],h["HEAD"]
    pair=phase("direct_clock_head",1800,dot_arms,T,J,h["push"],cw,hw)
    mj,mt=phase("direct_q_products",7866,mixtures,pair,q0,q1,raw_degree_first)
    need(OBS["scalar_products"]==14159,"direct route complete")
    z=phase("independent_strict_weights",160,pull_weights,True,mi,((HOP,5),(cw,4),(hw,4)))
    zt,bt=phase("independent_strict_dots",4944,push_pulled,Tgrade,(3,2,1,0),z,(NO1,ALL,ALL))
    A,B,C=a
    Jgrade=(A,h["minus"](A,B),h["minus"](B,C))
    z=phase("independent_frozen_weights",80,pull_weights,False,mi,((HOP,4),(cw,3),(hw,3)))
    zj,bj=phase("independent_frozen_dots",3402,push_pulled,Jgrade,(2,1,0),z,(ALL,ALL,ALL))
    zmj,zmt=phase("independent_q_products",7866,mixtures,(bj,bt),q0,q1,time_degree_first)
    res=(ht,mj,hj,mt)
    need(res==(zt,zmj,zj,zmt)
         and tuple((i,j) for i,row in enumerate(res) for j in row)==TARGETS
         and all(len(res[i][j])==N for i,j in TARGETS)
         and OBS["scalar_products"]==CAPS["scalar_products"] and OBS["exact_divisions"]==68
         and OBS["packed_products"]==0,"exact signed comparisons, widths and fixed schedule")
    k=NS+"W0I3RightDefectPremixOperandsTailData.lean"
    data=emit(res)
    order=(sha(data)+"  "+PRE+k+"\n").encode("ascii")
    receipt={
        "status":"PASS","selector":SEL,"retained":N,"targets":TARGETS,"existing_references":[[0,1],[1,1]],
        "fresh_signed_coefficients":224,"paired_independent_comparisons":224,
        "generator_sha256":sha(Path(__file__).read_bytes()),"data_sha256":sha(data),"order_sha256":sha(order),
        "input_pins":pins,"pinned_input_bytes":ib,"caps":CAPS,"observed":OBS,"ledger":LEDGER,
        "windows":{"powers":[16,16,16],"q0":16,"q1_div_x":15},
        "scope":"14 existing-cone operands only; no old selected output replay, final XF, F, marked or Lean",
    }
    rb=(json.dumps(receipt,sort_keys=True,indent=2)+"\n").encode("utf-8")
    need(len(data)<=CAPS["data_bytes"] and len(data)+len(order)+len(rb)<=CAPS["output_bytes"],
         "small single data module and receipt")
    out.mkdir()
    (out/k).write_bytes(data)
    (out/"ORDER.sha256").write_bytes(order)
    (out/"receipt.json").write_bytes(rb)
    print(f"PASS {SEL} 30611/0/68 bits {OBS['scalar_bits']} data {sha(data)} receipt {sha(rb)}")


if __name__=="__main__":
    main()
