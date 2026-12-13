#!/usr/bin/env python3
"""One actual opening/grade ingress coefficient: BE row 0, z^1, X^1."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re

PRE = "ai-generated/lean/RKCert/ReviewedNative/"
NS = "SDIRK8CleanOpeningArchiveNearZeroQuadratic"
AR = "SDIRK8CleanOpeningArchive"
SEL = "w0-i3-incidence-be0-open-z1-order1"
PINS = {
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveBrackets.lean": "64fd8ecd4e1eb097485631d81c23cb993d2c33ec66f8a1e427c7091f00f803b5",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveIncidence.lean": "38d970d6091776571ed32dd7589692c059dfceeb1ff54cabbe3f4ea2651eb6ce",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticI3ShortRearGradeCoeffs.lean": "e47395a20a2793060444e0749db64a63541d716bbec371d31d735aeb78843c4e",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticI3ShortRearGradeRows.lean": "5132027550634520bd63d5c0bde21781b9cc853d185dd07054fb5117f684f6d7",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticJetLiteral.lean": "90f0382645f74390804ad3a45af35cfb3809493e68dbc3db3817ad6f33d1578e",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C2StrictCircuit.lean": "617de66bb20c7c8847e9fd3773acf448f33634bdf0d73ffe487cc9d7ace57d32",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0Cube.lean": "57a0aba3039ac37bb498cd180dc682f83534075b00ca0e8eeb7d27fff18c812b",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3IntegralOpeningReads.lean": "f8f1550e2c6fb2eac305173abeb3443fa0ae49bd3c1c9f39f6802c250d154203",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0PaidBank.lean": "56ea9243a3a9735f791fa67da6b50f77cc105e4bc7ba4684d360d9265b5e243e",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0Power4.lean": "68927236590d83503b5d31523800c210d6bda96444da7472423fe2a09bbdc8cd",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0Power5.lean": "3e7641675adb43e7c0de73929c2e21f269cc24d181bc9fcb985a41e5050ffaa2",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0Square.lean": "b983537fc9cda416483885c30d87dd770fafc60e93f49af7fa4746c978f98f93",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0TapeInput.lean": "94477cb7401250b8d25dc579d853f9bf102ab4ea5baa06c159a89c50c8ecc690",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveVerticalCenter2Suffix.lean": "b4361ed6d6f3578065197e98d44c8b06a102112b33a10e695c79d4457922d3f9"
}
INPUT_BYTES = 178487
PICKS = ((1,1),(1,0),(0,0),(2,0))
Q1 = (12,14,-54,-28,42,-10)
Q2 = (-4,-6,16,16,-12,2)
CAPS = {"scalar_products":205,"scalar_bits":384,"exact_divisions":1,"packed_products":0,
        "input_file_bytes":131072,"input_bytes":262144,"output_bytes":12288}
OBS = {"scalar_products":0,"scalar_bits":0,"exact_divisions":0,"packed_products":0}


def need(ok,msg):
    if not ok:
        raise SystemExit(msg)


def sha(b):
    return hashlib.sha256(b).hexdigest()


def check(n):
    bits=abs(n).bit_length()
    need(bits<=CAPS["scalar_bits"],"signed register cap")
    OBS["scalar_bits"]=max(OBS["scalar_bits"],bits)
    return n


def mul(a,b):
    OBS["scalar_products"]+=1
    need(OBS["scalar_products"]<=CAPS["scalar_products"],"product cap")
    return check(a*b)


def take_den(a,b):
    OBS["exact_divisions"]+=1
    need(b>0 and OBS["exact_divisions"]<=CAPS["exact_divisions"],"real V1 denominator cap")
    q,r=divmod(a,b)
    need(r==0,"unpaid or non-exact denominator")
    return check(q)


def pin(root,name,expected):
    f=root/name
    need(f.is_file() and not f.is_symlink() and f.resolve()==f
         and f.stat().st_size<=CAPS["input_file_bytes"],"immutable input "+name)
    raw=f.read_bytes()
    need(len(raw)<=CAPS["input_file_bytes"] and sha(raw)==expected,"input digest "+name)
    return raw


def between(s,a,b):
    need(s.count(a)==s.count(b)==1 and s.index(a)<s.index(b),"immutable source anchors")
    return "".join(s.split(a,1)[1].split(b,1)[0].split())


def vector(s,mark,n):
    need(s.startswith("![") and s.endswith("]"),"immutable vector delimiters")
    r=re.findall(re.escape(mark)+r"\[([^\[\]]*)\]",s[2:-1])
    need(len(r)==n and s[2:-1]==",".join(mark+"["+x+"]" for x in r),"immutable row shapes")
    return r


def guard(s,base):
    c=lambda t:"".join(t.split())
    opening=c(s("W0I3IntegralOpeningReads"))
    need("p0=⟨X*(4+o),2⟩" in opening and "leto:=C((a+b)^3-9*(a+b))" in opening
         and "p(archiveOpeningIndex(omitThreei))" in c(base("VerticalCenter2Suffix"))
         and "defarchiveOpeningIndex(i:Fin4):Fin6:=⟨i.val," in c(base("Incidence"))
         and "defomitThree(i:Fin3):Fin4:=⟨i.val," in c(base("VerticalCenter2Suffix")),
         "exact ordinary row 0")
    need("c0*O-(c1*q+c2*y)*E" in c(s("I3ShortRearGradeRows"))
         and "quadraticI3GradedBEdp(g*x.z)(x.z-x.x)" in c(s("I3ShortRearGradeRows"))
         and "defquadraticI3RearQuinticTerms(d:R)(p:Fin6→R):Fin6→R:="
             "![d^5,d^4*p0,d^3*p1,d^2*p2,d*p3,p4]" in c(s("I3ShortRearGradeCoeffs"))
         and "12*T0+14*T1-54*T2-28*T3+42*T4-10*T5," in c(s("I3ShortRearGradeCoeffs"))
         and "-4*T0-6*T1+16*T2+16*T3-12*T4+2*T5]" in c(s("I3ShortRearGradeCoeffs")),
         "literal coefficient of minus E and exact quintic powers")
    b=c(base("Brackets"))
    need("defarchiveBeta(v:R):=1+2*v-v^2" in b and "defarchiveFeed(v:R):=4*v-archiveBetav*(2-v)" in b
         and "-2*(3*v-2)*(2+v)+4*archiveFeedv,2*(3*v-2)-archiveFeedv]" in b
         and "(-6*k-3*B*t1-2*t2*(B-1))*q+(6*k-2*t2*(B+1))*y" in b,
         "independent original archiveRearD formula")
    need("![quadraticW0Tape,quadraticW0SquareRemainder,quadraticW0CubeRemainder,"
         "quadraticW0Power4Remainder,quadraticW0Power5Remainder,quadraticW0Power6Remainder]" in c(s("W0PaidBank"))
         and ".minus(.coeff(-9)(p0))(p2)" in c(s("W0C2StrictCircuit")),"paid power bank and omega fold")


def ingress(raw):
    s=lambda k:raw[PRE+NS+k+".lean"].decode("utf-8")
    base=lambda k:raw[PRE+AR+k+".lean"].decode("utf-8")
    guard(s,base)
    power=1
    for _ in range(18):
        power=mul(power,13)
    d=mul(4,power)
    dr=[1,d]
    for _ in range(2,6):
        dr.append(mul(d,dr[-1]))
    tape=s("W0TapeInput")
    need("def quadraticW0Den : ℕ := 4*13^18" in tape and d==449821627807829572516
         and between(tape,"def quadraticW0CentreTape : Fin 4→ℤ :=","def quadraticW0JetNumerator")==
             "lets:ℤ:=13^18![6*s,11*s,0,-s]",
         "signed V1 center and original D")
    j=vector(between(s("JetLiteral"),"def quadraticJetLimbData : Fin 18 → Fin 4 → ℤ × ℕ :=",
                     "\nvariable {R :"),"!",18)[0]
    r=re.findall(r"\((-?0x[0-9a-f]{1,3}|0),(0x[0-9a-f]{1,2}|1)\)",j)
    need(len(r)==4 and j==",".join("("+n+","+q+")" for n,q in r),"first jet row original layout")
    a,b=r[1]
    v1=[mul(int(a,16),take_den(d,int(b,16))),mul(11,power),mul(6,power),0]
    allv=[v1]
    for k,digits in (("Square",37),("Cube",54),("Power4",72),("Power5",89)):
        r=vector(between(s("W0"+k),f"def quadraticW0{k}Remainder : QuadraticTimeTapes :=",
                         f"def quadraticW0{k}Carry : QuadraticTimeTapes :="),"",4)
        limbs=[x.split(",") for x in r]
        need(all(len(x)==33 for x in limbs),"paid width33 powers")
        vals=[limbs[j][n] for j,n in PICKS]
        need(all(re.fullmatch(rf"-?0x[0-9a-f]{{1,{digits}}}",x) for x in vals),
             "paid selected power slots with proved digit budget")
        allv.append([check(int(x,16)) for x in vals])
    terms=[[dr[5] if (j,n)==(0,0) else 0] for j,n in PICKS]
    for k,z in enumerate(allv,1):
        for row,a in zip(terms,z):
            row.append(mul(dr[5-k],a) if k<5 else a)
    need(OBS["scalar_products"]==42 and OBS["exact_divisions"]==1,"input/grade ledger")
    return terms


def dot(x,y):
    need(len(x)==len(y)==6,"degree ≤5 grade vector")
    acc=0
    for a,b in zip(x,y):
        acc=check(acc+mul(a,b))
    return acc


def direct(t):
    c2=[dot(Q2,v) for v in t]
    c1=dot(Q1,t[1])
    return check(mul(2,c2[0])+mul(2,c1)-mul(4,c2[1])+mul(9,c2[2])+c2[3])


def add(a,b,sign=1):
    # sign only selects addition or subtraction, not a counted product.
    p=[0]*max(len(a),len(b))
    for i,x in enumerate(a):
        p[i]=x
    for i,x in enumerate(b):
        p[i]=check(p[i]+x if sign==1 else p[i]-x)
    return p


def scale(a,s):
    return [mul(s,x) for x in a]


def small_product(a,b):
    n=len(a)+len(b)-1
    need(n<=6,"small independent stencil only")
    p=[0]*n
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            p[i+j]=check(p[i+j]+mul(x,y))
    return p


def independent(t):
    beta=[1,2,-1]
    feed=add([0,4],small_product(beta,[2,-1]),-1)
    s1=add(scale(small_product([-2,3],[2,1]),-2),scale(feed,4))
    s2=add(scale([-2,3],2),feed,-1)
    c1=add(add(scale(feed,-6),scale(small_product(beta,s1),3),-1),
           scale(small_product(s2,add(beta,[1],-1)),2),-1)
    c2=add(scale(feed,6),scale(small_product(s2,add(beta,[1])),2),-1)
    need(tuple(c1)==Q1 and tuple(c2)==Q2,"checked original source polynomial stencils")
    need(OBS["scalar_products"]==157,"independent degree-five stencil ledger")
    # Pull the affine opening into the homogeneous monomial weights
    # before reading any signed coefficient; unlike direct C1/C2 sums.
    ws=(scale(c2,2),add(scale(c1,2),scale(c2,-4)),scale(c2,9),c2)
    y=0
    for w,z in zip(ws,t):
        y=check(y+dot(w,z))
    return y


def data(a):
    return f"""module
public import RKCert.ReviewedNative.IntegerPolyRootReplay

@[expose] public section

/-! A single candidate for the actual BE row zero opening/power
ingress: time slot one, signed radical limb one. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

def quadraticW0I3IncidenceBE0OpenZOneOrderOne : ℤ := {hex(a)}

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
""".encode("utf-8")


def main():
    p=argparse.ArgumentParser(allow_abbrev=False)
    for k in ("repo","out","selector"):
        p.add_argument("--"+k,action="append",required=True)
    x=p.parse_args()
    need(len(x.repo)==len(x.out)==1 and x.selector==[SEL],"one fixed opening/power coefficient only")
    root,out=Path(x.repo[0]),Path(x.out[0])
    need(root.is_absolute() and root.is_dir() and root.resolve()==root,"canonical source root")
    need(out.is_absolute() and out.parent.is_dir() and out.parent.resolve()==out.parent
         and not out.is_relative_to(root) and not os.path.lexists(out),"absent isolated output")
    raw={k:pin(root,k,v) for k,v in PINS.items()}
    ib=sum(map(len,raw.values()))
    need(len(raw)==14 and ib==INPUT_BYTES and ib<=CAPS["input_bytes"],"exact pins and byte budget")
    t=ingress(raw)
    u=direct(t)
    need(OBS["scalar_products"]==76,"direct coefficient ledger")
    v=independent(t)
    need(u==v and OBS["scalar_products"]==205 and OBS["exact_divisions"]==1
         and OBS["packed_products"]==0,"exact coefficient and operation ledger")
    k=NS+"W0I3IncidenceBE0OpenOneData.lean"
    d=data(u)
    o=(sha(d)+"  "+PRE+k+"\n").encode("ascii")
    r={"status":"PASS","selector":SEL,"row":0,"radical":1,"time_order":1,"slots":PICKS,
       "power_scope":"V^1..V^5 paid, only first two time slots, no new power",
       "generator_sha256":sha(Path(__file__).read_bytes()),"data_sha256":sha(d),"order_sha256":sha(o),
       "input_pins":PINS,"pinned_input_bytes":ib,"caps":CAPS,"observed":OBS,
       "scope":"one BE opening/power coefficient; no suffix, determinant or Lean"}
    rb=(json.dumps(r,sort_keys=True,indent=2)+"\n").encode("utf-8")
    need(len(d)+len(o)+len(rb)<=CAPS["output_bytes"],"output byte cap")
    out.mkdir()
    (out/k).write_bytes(d)
    (out/"ORDER.sha256").write_bytes(o)
    (out/"receipt.json").write_bytes(rb)
    print(f"PASS {SEL} 205/0/1 bits {OBS['scalar_bits']} data {sha(d)} receipt {sha(rb)}")


if __name__=="__main__":
    main()
