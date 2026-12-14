#!/usr/bin/env python3
"""Generate the primitive SDIRK8 grouped nodal square C, but not E or an inverse.

Usage: export-primitive-c.py DATA.lean AArmData.lean MArmData.lean [--core path]
Outputs generated Lean data by default, exact independent JSON with --json, or
one replay fixture with --gate. Requires python-flint 0.9. No network or writes.
"""
import argparse
import ast
import hashlib
import math
from pathlib import Path
import re
import sys
from flint import fmpz_poly as Z

PINS = ("c46942bad653539cbddce811cdb915b872ce21a8c6f3008b0ba99724c246365c",
        "8dde942f336898db7d054df1d8e73809a615c10966be98f3e73048f709cda080",
        "5810b353b061024ad4aa9cf18eb559846fd2636091ab806c0a75ad29a6962901")
CORE = "c4fd4b46ad7a15cf2bb9dcb94d4dd315dcb05516a5410fb6f9aa86d34d40afe2"
FULL_C = "a9cd4226452595ab12c19db4a00e4c64b260769d2f5be860e6ffcd0f7dbf859d"
PRIMITIVE_C = "206b74c117fa1b1ab430cc048b2e8337b6c5785f24c96cefbba1e8c94bdd8f6e"
CONTENT_C = "c4f02d6564dac1e10746c709bec11a43327e55c2c0142eca693e71fec6fa40a1"
NS = "RKResearch.Certified.SDIRK8ACWordWitness.PrimitiveC"
N = 1184
PREFIX=[["lin",0,1,"1","-1"],["mul",2,5],["mul",6,3],["mul",7,4]]
SQUARE=[["mul",0,0],["mul",0,1],["mul",1,1],["lin",2,3,"1","2"],["lin",5,4,"1","1"]]
GATES = {
    "CArmGateCross": ("cross_checked", "crossEnv crossOps crossRows", 832),
    "CArmGateA": ("a_checked", "aEnv aOps [aJoinRow]", 1856),
    "CArmGateM": ("m_checked", "mEnv mOps [fullJoinRow]", 2944),
    "CArmGateLo": ("lo_checked", "loEnv loOps [lowSquareRow]", 2880),
    "CArmGateMix": ("mix_checked", "mixEnv mixOps [middleProductRow]", 2688),
    "CArmGateHi": ("hi_checked", "hiEnv hiOps [highSquareRow]", 2560),
    "CArmGateSum": ("sum_checked", "sumEnv sumOps sumRows", N),
}

if not __debug__:
    raise RuntimeError("do not use Python -O")
if hasattr(sys,"set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)

def sha(b):
    return hashlib.sha256(b).hexdigest()

def magnitude(n):
    return n.to_bytes((n.bit_length()+7)//8,"big")

def fingerprint(p):
    xs=[int(a) for a in p]
    h=hashlib.sha256(len(xs).to_bytes(4,"big"))
    for a in xs:
        q=magnitude(abs(a))
        h.update(bytes([int(a<0)])+len(q).to_bytes(4,"big")+q)
    return h.hexdigest()

def load_core(path):
    txt=path.read_bytes()
    assert sha(txt)==CORE
    namespace={"__name__":"_pinned_scaled_arm","__file__":str(path)}
    exec(compile(txt,str(path),"exec"),namespace)
    return namespace

def read_value(s,name):
    m=re.search(r"^def "+name+r" : Value := ⟨(\d+), (\[[^]]+\])⟩",s,re.M)
    assert m
    return [m[1],list(map(str,ast.literal_eval(m[2])))]

def generate(core,paths):
    data=[p.read_bytes() for p in paths]
    assert tuple(map(sha,data))==PINS
    s,a,m=[p.decode() for p in data]
    P,D,centers=core["inputs"](paths[0])
    unpack,pack=core["unpack"],core["pack"]
    value,product=core["value"],core["product"]
    split,block=core["split"],core["block"]
    audit=core["audit"]
    assert D%13==0
    d=D//13
    Zc=Z([0,d])
    fs=Z([-1])
    for k in (26,65,104,104,143,182):
        fs*=Z([-k,1])
    assert list(map(int,fs))==[-475730295040,40705594176,-1270507524,19333600,-154635,624,-1]
    F=(3456*13**3*d**9,fs)
    ma,aa=(unpack(read_value(q,"differenceOut")) for q in (m,a))
    ha,hm=(unpack(read_value(q,"armOut")) for q in (a,m))
    seeds=[ma,aa,F,ha,hm]
    first,fspec,H=block(P,PREFIX,seeds,(832,1856,2944))
    assert [r["cost_bits"] for r in fspec]==[808,808,1824,2900]
    rad=1<<N
    c,p=H
    lo=Z([int(a)%rad for a in p]);hi=Z([int(a)//rad for a in p])
    assert lo+rad*hi==p
    limbs=[(c,lo),(c*rad,hi)]
    second,sspec,C=block(P,SQUARE,limbs,(2880,2688,2560))
    assert [r["cost_bits"] for r in sspec]==[2821,2650,2507,3818,4857]
    Dv=product(ma)-product(aa)
    assert Dv==(centers["a"]**2-centers["m"]**2)%P
    assert product(H)==product(F)*Dv*product(ha)*product(hm)%P
    assert product(C)==product(H)**2%P and split(product(C))==C
    # Independently read all five reflected raw nodal factors.
    da,pa=core["seed"](s,"aSeed");dm,pm=core["seed"](s,"mSeed")
    X=[Z([D]),Z([4*D]),Z([7*D]),(D//da)*pa,(D//dm)*pm]
    X.extend([Zc-x for x in X[::-1]])
    M=Z([1]);orb=Z([1])
    for i,x in enumerate(X[:5]):
        M=M*(2*x-Zc)%P
        for j,u in enumerate(X):
            if i!=j:
                orb=orb*(x-u)%P
    assert product(C)==4**20*M*orb%P
    assert fingerprint(product(C))==FULL_C and fingerprint(C[1])==PRIMITIVE_C
    assert sha(magnitude(C[0]))==CONTENT_C
    base={"format":"scaled-residue-chain-1","selector":[str(int(v)) for v in P],"degree":28}
    payload={
        "inputs_sha256":list(PINS),
        "arithmetic_core_sha256":CORE,
        "limb_width":N,
        "prefix":base|dict(leaves=list(map(value,seeds)),program=PREFIX,rows=first,verified=fspec,chunks=[[0,2],[2,3],[3,4]]),
        "square":base|dict(leaves=list(map(value,limbs)),program=SQUARE,rows=second,verified=sspec,chunks=[[0,1],[1,2],[2,3],[3,5]]),
        "full_C_sha256":FULL_C,
        "primitive_C_sha256":PRIMITIVE_C,
        "content_C_sha256":CONTENT_C,
    }
    import json
    payload=core["js"](payload)
    parsed=json.loads(payload)
    pre=audit(P,parsed["prefix"]);sq=audit(P,parsed["square"])
    assert sq[0]==limbs[0] and sq[1]==limbs[1] and pre[-1]==H and sq[-1]==C
    return payload,parsed

def render(p):
    def zp(a):
        return "[\n  "+",\n  ".join(a)+"\n]"
    def row(n,r):
        b=f"def {n}Residue : ZP := {zp(r['value'][1])}\n\n"
        if "lin" in r["check"]:
            g,h,l,k=r["check"]["lin"]
            return b+f"def {n}Common : Int := {g}\ndef {n}Local : Int := {k}\n"+f"def {n}Witness : Witness := .lin {n}Common ({h}) ({l}) {n}Local\n\n"
        w,k,q=r["check"]["mul"]
        return b+f"def {n}Local : Int := {k}\ndef {n}Quotient : ZP := {zp(q)}\n\n"
    head=f"""module

public import RKCert.ReviewedNative.PackedScaledResidueChain

@[expose] public section

/-! Generated primitive residue witnesses. Scales of represented results are
computed from the fixed operation graph, not supplied as large literals. -/
namespace {NS}
open IntegerPolyRootReplay IntegerPolyRootReplay.ScaledResidueChain

"""
    rows=(zip(("cross","fixEdge","aJoin","fullJoin"),p["prefix"]["rows"],strict=True),
          zip(("lowSquare","middleProduct","highSquare","squareLead","grouped"),p["square"]["rows"],strict=True))
    out=head+"".join(row(n,r) for rs in rows for n,r in rs)+f"end {NS}\n"
    return out.encode("utf-8")

def fixture(which):
    name,statement,width=GATES[which]
    return f"""module

public import AuditSDIRK8PrimitiveCCircuit

public section
namespace {NS}
open IntegerPolyRootReplay IntegerPolyRootReplay.ScaledResidueChain

local instance (p : ZP) (env : List Value) (ops : List Op) (rows : List Row) :
    Decidable (traceOK p env ops rows) :=
  traceDecide p env ops rows

set_option exponentiation.threshold {width} in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem {name} : traceOK P {statement} := by
  decide +kernel

end {NS}
""".encode("utf-8")

def main():
    q=argparse.ArgumentParser(description=__doc__)
    q.add_argument("data",type=Path)
    q.add_argument("a_arm",type=Path)
    q.add_argument("m_arm",type=Path)
    q.add_argument("--core",type=Path)
    fmt=q.add_mutually_exclusive_group()
    fmt.add_argument("--json",action="store_true")
    fmt.add_argument("--gate",choices=tuple(GATES))
    f=q.parse_args()
    if f.gate:
        sys.stdout.buffer.write(fixture(f.gate))
        return
    core=load_core(f.core if f.core is not None else Path(__file__).with_name("export-primitive-centered-arms.py"))
    raw,p=generate(core,(f.data,f.a_arm,f.m_arm))
    sys.stdout.buffer.write(raw if f.json else render(p))

if __name__=="__main__":
    main()
