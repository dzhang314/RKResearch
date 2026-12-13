#!/usr/bin/env python3
"""One checkpoint of the accepted right-defect premix: row 0, radical 1."""
import argparse
import ast
import hashlib
import json
import os
from pathlib import Path
import re

PRE = "ai-generated/lean/RKCert/ReviewedNative/"
NS = "SDIRK8CleanOpeningArchiveNearZeroQuadratic"
C2 = "ai-generated/research/sdirk8-w0-c2b-native-coordinate/exact-w0-c2b.py"
LEFT = "ai-generated/research/sdirk8-w0-i3-middle-left-one/exact-w0-i3-middle-left-one.py"
PILOT = "ai-generated/research/sdirk8-w0-i3-right-defect-one/"
SEL = "w0-right-defect-premix-ht-one"
PINS = {
    "ai-generated/lean/RKCert/ReviewedNative/GradedIntegralWord.lean": "43bb9d8aa1acd82ac84b689f9fe6d0731f27d77d26f546563d0b944f9da24b9e",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticI3RightDefectConcreteCircuit.lean": "dbe00d488125e8bce7ad6c15e29ce29461f957ceaec5896c0c6ef1e2f4db8bb9",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticI3RightDefectRowCheckpoints.lean": "198d461cdca98f3bd34601c2e130e3f6dd4c53d12a4f5bab78f694c02af513f7",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticJetLiteral.lean": "90f0382645f74390804ad3a45af35cfb3809493e68dbc3db3817ad6f33d1578e",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0Cube.lean": "57a0aba3039ac37bb498cd180dc682f83534075b00ca0e8eeb7d27fff18c812b",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightDefectOneData.lean": "f9d91da75be54da84c70963a7a6b9777efc8f5fdda738a7e4d613d79d6512c14",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightDefectPremixExpr.lean": "31e04642b8e71018b9ead29ee7d3b8b5a656a961d031bb9a03893094089ed0dd",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0Square.lean": "b983537fc9cda416483885c30d87dd770fafc60e93f49af7fa4746c978f98f93",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0TapeInput.lean": "94477cb7401250b8d25dc579d853f9bf102ab4ea5baa06c159a89c50c8ecc690",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveQ0Factor.lean": "e95abbc41e3f05854fdb911efea42de77dc48349b94f4903ca89883bbeb45283",
    "ai-generated/research/sdirk8-w0-c2b-native-coordinate/exact-w0-c2b.py": "dc165890327a49cb2fc066a845a5d0ad2cd421864207e4ec04cf95052e8bfab9",
    "ai-generated/research/sdirk8-w0-i3-middle-left-one/exact-w0-i3-middle-left-one.py": "66e5a73310e5e82a13ef741f00757801dde1a07299f6f4caf6b7d2f66dd26816",
    "ai-generated/research/sdirk8-w0-i3-right-defect-one/ORDER.sha256": "8a43ea6851e3c83fbb58cdce4c49a04582f68c26b09892bfcd978751d8bdd628",
    "ai-generated/research/sdirk8-w0-i3-right-defect-one/exact-w0-i3-right-defect-one.py": "f126898a0ba1c43c24b9c5afd928993e63053cf15ba3c47c7aeb33187bbe125a",
    "ai-generated/research/sdirk8-w0-i3-right-defect-one/receipt.json": "4561086a78cd87acfe1f5297770f6f02398e9528fd58ded2cbcce6da7eafd527"
}
N = 16
Z = (0,0,0)
WEIGHTS = ((-8,-3,3),(10,5,2),(2,-4,1),(-4,2,0))
CAPS = {"scalar_products":3028,"scalar_bits":768,"exact_divisions":53,"packed_products":0,
        "input_file_bytes":131072,"input_bytes":262144,"output_bytes":12288}
OBS = {"scalar_products":0,"scalar_bits":0,"exact_divisions":0,"packed_products":0}


def need(ok,msg):
    if not ok:
        raise SystemExit(msg)


def sha(b):
    return hashlib.sha256(b).hexdigest()


def check(x):
    n=abs(x).bit_length()
    need(n<=CAPS["scalar_bits"],"checkpoint coefficient bound")
    OBS["scalar_bits"]=max(OBS["scalar_bits"],n)
    return x


def mul(a,b):
    OBS["scalar_products"]+=1
    need(OBS["scalar_products"]<=CAPS["scalar_products"],"checkpoint product count")
    return check(a*b)


def div_exact(a,b):
    OBS["exact_divisions"]+=1
    need(b>0 and OBS["exact_divisions"]<=CAPS["exact_divisions"],"exact input division")
    x,y=divmod(a,b)
    need(y==0,"denominator mismatch")
    return check(x)


def path(k):
    return PRE+NS+k+".lean"


def pin(root,name,expected):
    f=root/name
    need(f.is_file() and not f.is_symlink() and f.resolve()==f
         and f.stat().st_size<=CAPS["input_file_bytes"],"immutable source "+name)
    b=f.read_bytes()
    need(len(b)<=CAPS["input_file_bytes"] and sha(b)==expected,"source digest "+name)
    return b


def helpers(raw):
    h={"need":need,"mul":mul,"check":check,"div_exact":div_exact,"re":re}
    for name,defs in ((C2,("before","rows_of")),(LEFT,("mass_routes",))):
        t=ast.parse(raw[name],filename=name)
        got=[f for f in t.body if isinstance(f,ast.FunctionDef) and f.name in defs]
        need(tuple(f.name for f in got)==defs,"lexical/mass helper filter")
        exec(compile(ast.Module(body=got,type_ignores=[]),name,"exec"),h)
    return h


def triples(row):
    # Validate every literal token, but decode only source radical limbs 0,1,2.
    z=re.findall(r"\((-?0x[0-9a-f]{1,98}|0),(0x[0-9a-f]{1,28}|1)\)",row)
    need(len(z)==4 and row==",".join(f"({a},{b})" for a,b in z),"original jet token shape")
    return [(check(int(a,16)),check(int(b,16))) for a,b in z[:3]]


def ingress(raw,h):
    s=lambda k:raw[path(k)].decode("utf-8")
    before,rows=h["before"],h["rows_of"]
    compact=lambda x:"".join(x.split())
    c=compact(s("I3RightDefectConcreteCircuit"))
    stage=compact(s("I3RightDefectRowCheckpoints"))
    src=compact(s("W0I3RightDefectPremixExpr"))
    need("![i3DEPremixDot0T,i3DEPremixMixJ,i3DEPremixDot0J,i3DEPremixMixT]" in stage
         and "letT:=i3DEStrict16" in stage
         and "i3DSum4(fun i=>i3DEActfalseij(i3DEVHopni))".replace(" ","") in c
         and "![(-8,-3,3),(10,5,2),(2,-4,1),(-4,2,0)]" in c
         and "i3DSum4(funj=>i3DEFixedkj(pj))" in src,"exact source checkpoint window")
    r=json.loads(raw[PILOT+"receipt.json"])
    data=path("W0I3RightDefectOneData")
    need(r["status"]=="PASS" and r["radical_limb"]==1 and r["retained"]==15
         and r["data_sha256"]==PINS[data] and r["order_sha256"]==PINS[PILOT+"ORDER.sha256"]
         and r["generator_sha256"]==PINS[PILOT+"exact-w0-i3-right-defect-one.py"]
         and raw[PILOT+"ORDER.sha256"]==(PINS[data]+"  "+data+"\n").encode("ascii")
         and r["observed"]["scalar_products"]==35172,"pilot result provenance")
    p=1
    for _ in range(18):
        p=mul(p,13)
    d=mul(4,p)
    d2=mul(d,d)
    d3=mul(d2,d)
    t=s("W0TapeInput")
    need(d==449821627807829572516 and "def quadraticW0Den : ℕ := 4*13^18" in t
         and before(t,"def quadraticW0CentreTape : Fin 4→ℤ :=","def quadraticW0JetNumerator")==
            "lets:ℤ:=13^18![6*s,11*s,0,-s]","actual first power input")
    j=rows(before(s("JetLiteral"),"def quadraticJetLimbData : Fin 18 → Fin 4 → ℤ × ℕ :=",
                  "\nvariable {R :"),"!",18)
    P=[(mul(6,p),mul(11,p),0)]
    for row in j[:N-1]:
        z=tuple(mul(x,div_exact(d,y)) for x,y in triples(row))
        need(all(abs(c).bit_length()<=289 for c in z),"first power bit bound")
        P.append(z)
    bank=[P]
    for k,digits in (("Square",103),("Cube",121)):
        token=before(s("W0"+k),f"def quadraticW0{k}Remainder : QuadraticTimeTapes :=",
                     f"def quadraticW0{k}Carry : QuadraticTimeTapes :=")
        p=[]
        for row in rows(token,"",4)[:3]:
            a=row.split(",")
            need(len(a)==33 and all(re.fullmatch(rf"-?0x[0-9a-f]{{1,{digits}}}",v) for v in a[:N]),
                 "exact paid power window")
            p.append([check(int(v,16)) for v in a[:N]])
        bank.append(list(zip(*p)))
    need(all(len(p)==N for p in bank) and OBS["exact_divisions"]==45,"three paid prefix shape")
    return d,d2,d3,bank


def scale(k,a):
    return [tuple(mul(k,x) for x in p) for p in a]


def plus(a,b):
    return [tuple(check(x+y) for x,y in zip(p,q)) for p,q in zip(a,b)]


def minus(a,b):
    return [tuple(check(x-y) for x,y in zip(p,q)) for p,q in zip(a,b)]


def sh(a,k):
    need(0<=k<=N and len(a)==N,"time shift shape")
    return [Z]*k+a[:N-k]


def lin(c,a):
    z=[Z]*N
    for x,p in zip(c,a):
        if x:
            z=plus(z,scale(x,p))
    return z


def hop(d,d2,d3,bank):
    a=[[(d3,0,0)]+[Z]*(N-1),scale(d2,bank[0]),scale(d,bank[1]),bank[2]]
    x=lin((0,0,-2,2),a)
    y=lin((0,-4,10,-4),a)
    z=lin((-4,10,-8,2),a)
    return (sh([tuple(-u for u in p) for p in x],3),sh(minus(x,y),2),sh(minus(y,z),1),z)


def direct(a,m):
    p=[0]*N
    for j,(c,b,s) in enumerate(WEIGHTS):
        s_j=[Z]*N
        for i,row in enumerate(a):
            s_j=plus(s_j,minus(scale(m[i+j+2],row),sh(scale(m[i+j+1],row),1)))
        v=[]
        for q0,q1,q2 in s_j:
            omega1=check(-mul(9,q0)-q2)
            v.append(check(mul(c,q1)+mul(b,omega1)))
        for k,piece in enumerate(v[:N-s]):
            p[k+s]=check(p[k+s]+piece)
    return p


def independent(a,m):
    # Push the small moment stencils onto the affine h(u) coefficients first.
    p=[0]*N
    for i,row in enumerate(a):
        plain,om=[0]*5,[0]*5
        for j,(c,b,s) in enumerate(WEIGHTS):
            plain[s]=check(plain[s]+mul(c,m[i+j+2]))
            plain[s+1]=check(plain[s+1]-mul(c,m[i+j+1]))
            om[s]=check(om[s]+mul(b,m[i+j+2]))
            om[s+1]=check(om[s+1]-mul(b,m[i+j+1]))
        for k,(q0,q1,q2) in enumerate(row):
            omega1=check(-mul(9,q0)-q2)
            for s in range(min(5,N-k)):
                p[k+s]=check(p[k+s]+mul(plain[s],q1)+mul(om[s],omega1))
    return p


def emit(x):
    return f"""module

public import RKCert.ReviewedNative.{NS}I3RightDefectRowCheckpoints

@[expose] public section

/-! One candidate checkpoint of the premix H·T row, z¹ only. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (ZP)

def quadraticW0I3RightDefectPremixHTOneRemainder : ZP :=
  [{",".join(map(hex,x))}]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
""".encode("utf-8")


def main():
    p=argparse.ArgumentParser(allow_abbrev=False)
    for k in ("repo","out","selector"):
        p.add_argument("--"+k,action="append",required=True)
    a=p.parse_args()
    need(len(a.repo)==len(a.out)==1 and a.selector==[SEL],"fixed premix row0 j1 only")
    root,out=Path(a.repo[0]),Path(a.out[0])
    need(root.is_absolute() and root.is_dir() and root.resolve()==root,"canonical source root")
    need(out.is_absolute() and out.parent.is_dir() and out.parent.resolve()==out.parent
         and not out.is_relative_to(root) and not os.path.lexists(out),"absent isolated output")
    need(len(PINS)==15,"exact source pin count")
    raw={f:pin(root,f,d) for f,d in PINS.items()}
    ibytes=sum(len(v) for v in raw.values())
    need(ibytes<=CAPS["input_bytes"],"aggregate source cap")
    h=helpers(raw)
    d,d2,d3,powers=ingress(raw,h)
    m,mi=h["mass_routes"]()
    g=hop(d,d2,d3,powers)
    need(OBS["scalar_products"]==612,"checkpoint ingress ledger")
    p=direct(g,m)
    need(OBS["scalar_products"]==2340,"direct checkpoint ledger")
    q=independent(g,mi)
    need(p==q and len(p)==N and OBS["scalar_products"]==3028 and OBS["exact_divisions"]==53,
         "strict source coordinate mismatch")
    k=NS+"W0I3RightDefectPremixHTOneData.lean"
    b=emit(p)
    order=(sha(b)+"  "+PRE+k+"\n").encode("ascii")
    receipt={
        "status":"PASS","selector":SEL,"retained":N,"operand":0,"radical_limb":1,
        "generator_sha256":sha(Path(__file__).read_bytes()),"data_sha256":sha(b),"order_sha256":sha(order),
        "source_power_window":[16,16,16],"source_radical_limbs":[0,1,2],
        "input_pins":PINS,"pinned_input_bytes":ibytes,"caps":CAPS,"observed":OBS,
        "scope":"only premix H·T checkpoint z1; no q or mixed operand, marked trace, F output, or Lean",
    }
    rb=(json.dumps(receipt,sort_keys=True,indent=2)+"\n").encode("utf-8")
    need(len(b)+len(order)+len(rb)<=CAPS["output_bytes"],"output cap")
    out.mkdir()
    (out/k).write_bytes(b)
    (out/"ORDER.sha256").write_bytes(order)
    (out/"receipt.json").write_bytes(rb)
    print(f"PASS {SEL} 3028/0/53 bits {OBS['scalar_bits']} data {sha(b)} receipt {sha(rb)}")


if __name__=="__main__":
    main()
