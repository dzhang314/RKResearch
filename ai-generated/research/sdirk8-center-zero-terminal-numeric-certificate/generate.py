#!/usr/bin/env python3
"""Exact center-zero terminal factors: no incidence determinant, Lean, or root selection."""
import ast
from dataclasses import dataclass
from hashlib import sha256
from itertools import combinations, zip_longest
import json
from math import factorial, prod
from pathlib import Path
import re
import sys

P = 1031
U = 559
CENTER = "SDIRK8CleanOpeningArchiveVerticalCenter0"
FINAL = CENTER + "TerminalFactorization"
FINAL_PIN = "56b95a1fc71efa1e32a052cbffbc435f583ac3c774edbfefcebdf0447f21a7f7"
CANON = {
    "GradedIntegralWord": "43bb9d8aa1acd82ac84b689f9fe6d0731f27d77d26f546563d0b944f9da24b9e",
    "IntegerPolyPacking": "be5b6b5b11ceed0cadff4f6506e52704644f07d27be848d382577e5a010b3227",
    "IntegerPackedExprEquality": "6e535e8654cdabea58bce606862db5b9eb944a9d2fcf93b5a6f99393d52212ed",
    "SDIRK8CleanOpeningArchiveQ0Factor": "e95abbc41e3f05854fdb911efea42de77dc48349b94f4903ca89883bbeb45283",
    "SDIRK8CleanOpeningArchiveNormalizedColumns": "dc6ca2af1868e29ae2d0e3edc6926434f39c90315ae49eed0a3a207fd7b83830",
    "SDIRK8CleanOpeningArchiveFrontExterior": "2aba0a90c526630bfd5d61489bf17743f14f47ca2978415fec4c4099d94e93e5",
    "SDIRK8CleanOpeningArchiveForward": "bf8a4f7ac10a7294a2e6f3ebb7b5d22ce7d4b2ac4cf3dacc33ca283f87064743",
    "SDIRK8CleanOpeningArchiveRawGuardTransfer": "885f716fd559851ad57e9509d1fe8ce843b3aae96cf46af81f2c233a8e5dae6e",
    "SDIRK8CleanOpeningArchiveExteriorPencil": "1e314aece02ccdcaa8480bb784a5430d7fe290742ff17a61278fff0aa1715c85",
    "SDIRK8CleanOpeningArchiveVerticalCenter2Row0Read": "627af4e286b6652a88d699c49859a90532db45fd168fe87690480faf5a4467b7",
    "SDIRK8CleanOpeningArchiveVerticalCenter2ProjectedFourthPeel": "fec76b56bf22bf590998eaf79cf2e1f97d7c37bf6bba3cadfe91fcea4cc681b7",
    "SDIRK8CleanOpeningArchiveVerticalCenter2TerminalClockFactor": "0a45b880e0179e1a6faacecf34e48bad82c88be316b3dd5a8177c8f7194e1461",
    "SDIRK8CleanOpeningArchiveVerticalCenter0Column0": "8102ab555d4c3f9f9a300a0d035f28d395364511485d819bc0250838dfc89be5",
    "SDIRK8CleanOpeningArchiveVerticalCenter0Column1": "c2de06c8375a7d5ccfe932bc4015282afedd07f62078cf9b81f5d13e33029dda",
    "SDIRK8CleanOpeningArchiveVerticalCenter0Column2A": "5ef48e487b5f5755c4947f927bc987a533a308087c04f3edacaa8fe483fb3032",
    "SDIRK8CleanOpeningArchiveVerticalCenter0Column3": "676f3eaef64387c5410692616a6f1896035686f7df87cbfc5fab27eaab5b541c",
    "SDIRK8CleanOpeningArchiveVerticalCenter0DeckExpr": "54483b85f6b488e9d6b00aab274a11801ac87be650d7c52c31422b932c80e895",
    "SDIRK8CleanOpeningArchiveVerticalCenter0R2ResidueUnit": "6ecf83646ed39374f4d90428d731b600294b1b8ee1a19b3527db6ba84f2b0605",
    "SDIRK8CleanOpeningArchiveVerticalCenter0R3ResidueCarry": "f5f2cf21bc910ad13f87faac9bccf33f6eb3e0a335af91c65b3c27e0cce55cc4",
    "SDIRK8CleanOpeningArchiveVerticalCenter0CompactSArithmetic": "8aa081af88f46f6ace3122c137472e04852134b9e87258989c859fd40f097045",
    "SDIRK8CleanOpeningArchiveVerticalCenter0FactorChecked": "88dd281b5143369935bab3b60293680e153a25b8381ef7fd6438c87130fa4573",
    "SDIRK8CleanOpeningArchiveVerticalCenter0TensorFactor": "ab837e1f53841e7c0f5fe6c989a86ec1319edd202842103a9ed697851789b337",
    "SDIRK8CleanOpeningArchiveVerticalCenter0GateDerivative": "d3db47203c50d869dff665df4c4b21234d34aadd46390aad21eeb6eb069307e8",
    "SDIRK8CleanOpeningArchiveVerticalCenter0BareFourthCube": "db625b3ae99329508f70a124e5b222056681ff448877c83de3cc567423f1e0d4",
    "SDIRK8CleanOpeningArchiveVerticalCenter0TerminalFourthMap": "22677c929c9ce772652cf7dc90cca5182bfd1cc4743ef9c2b201a3dda882d496",
    "SDIRK8CleanOpeningArchiveVerticalCenter0TerminalDeckRead": "873dd214c6d3264ab4de622f179d90a1867e2afc20fac2ad15acefb7d37ec8d5",
    "SDIRK8CleanOpeningArchiveVerticalCenter0ActualTerminalExtract": "501fb3d7b8d97da003c33a7b5b58b1155e1b9b669e37ec33d49f9191db7b49f2",
    "SDIRK8CleanOpeningArchiveVerticalCenter0TerminalClockFactor": "2f2a05d6a2afe703383bee7e1b00f798583426f7290f6d3f2e85762404da5cad",
    "SDIRK8CleanOpeningArchiveVerticalCenter0TerminalBareWord": "bbfa0c77f80e23707771cb7f40d371a3e08ed8a40c6e51f174519a29138b1775",
}
SLOT_CAPS = {"clock": 12, "scaleB": 38, "word": 28, "unit": 7}
BIT_CAPS = {"clock": 288, "scaleB": 224, "word": 512, "unit": 48}
OUTPUT_DATA = CENTER + "TerminalCertificateData.lean"

assert len(sys.argv) == 4 and not sys.flags.optimize
repo, final, out = map(lambda s: Path(s).resolve(), sys.argv[1:])
assert repo.is_dir() and out != repo and repo not in out.parents
assert not Path(sys.argv[3]).is_symlink() and not out.exists()
assert final.name == FINAL + ".lean" and final not in out.parents and out != final
native = repo / "ai-generated/lean/RKCert/ReviewedNative"
assert native.is_dir()
assert len(CANON) == 29 and FINAL not in CANON
texts = {}
for name, want in CANON.items():
    raw = (native / (name + ".lean")).read_bytes()
    assert sha256(raw).hexdigest() == want, name
    texts[name] = raw.decode("utf-8")
raw = final.read_bytes()
assert sha256(raw).hexdigest() == FINAL_PIN, FINAL
texts[FINAL] = raw.decode("utf-8")

def literal(module, name):
    mat = re.search(r"^def "+name+r" : [^=\n]+:= !?(\[[^\n]*\])[ \t]*$",texts[module],re.M)
    assert mat is not None,(module,name)
    return ast.literal_eval(mat[1])

def qliteral(module, name):
    mat = re.search(r"^def "+name+r" : [^=\n]+:=\s*[⟨(]\s*"
                    r"(\[[^\[\]\n]*\]\s*,\s*\[[^\[\]\n]*\])\s*[⟩)]",texts[module],re.M)
    assert mat is not None,(module,name)
    return tuple(tuple(a) for a in ast.literal_eval("("+mat[1]+")"))

c = tuple(literal(CENTER+"R2ResidueUnit","orientedMonic"))
r2 = tuple(literal(CENTER+"R2ResidueUnit","expectedR2"))
r3 = tuple(literal(CENTER+"R3ResidueCarry","expectedR3"))
srem = tuple(literal(CENTER+"CompactSArithmetic","compactSRemainder"))
assert c == (565,675,284,1)
assert (r2,r3,srem) == ((550,439,671),(882,754,322),(380,368,304))
assert "def mass (j : ℕ) : ℕ := 40320/j.factorial" in texts["GradedIntegralWord"]

def trim(xs):
    xs = list(xs) or [0]
    while len(xs)>1 and not xs[-1]: xs.pop()
    return tuple(xs)

@dataclass(frozen=True)
class Poly:
    a: tuple
    cap: int

def atom(a):
    a=trim(a)
    assert len(a)<=38 and all(type(x) is int for x in a)
    return Poly(a,sum(map(abs,a)))

def add(a,b,sign=1):
    aa=trim(x+sign*y for x,y in zip_longest(a.a,b.a,fillvalue=0))
    return Poly(aa,a.cap+b.cap)

def sc(s,a): return Poly(trim(s*x for x in a.a),abs(s)*a.cap)

def mul(a,b):
    n=len(a.a)+len(b.a)-1
    assert n<=38,(len(a.a),len(b.a))
    q=[0]*n
    for i,x in enumerate(a.a):
        for j,y in enumerate(b.a): q[i+j]+=x*y
    return Poly(trim(q),a.cap*b.cap)

def plus(*a):
    r=atom((0,))
    for x in a: r=add(r,x)
    return r

def times(*a):
    r=atom((1,))
    for x in a: r=mul(r,x)
    return r

def monomial(n,coeff=1):
    assert 0<=n<38
    return atom((0,)*n+(coeff,))

def at(a,x):
    r=0
    for k in reversed(a): r=x*r+k
    return r

def point_set(cap):
    # Distinct nonzero integer points; never a search for roots of C.
    assert cap>0
    return tuple(range(1,cap+1))

def modp(a): return trim(k%P for k in a)

def moddiv(a,b):
    a,b=modp(a),modp(b)
    assert b!=(0,)
    w=list(a)
    q=[0]*max(1,len(a)-len(b)+1)
    inv=pow(b[-1],-1,P)
    for k in range(len(a)-len(b),-1,-1):
        z=w[k+len(b)-1]*inv%P
        q[k]=z
        for j,t in enumerate(b): w[k+j]=(w[k+j]-z*t)%P
        assert not w[k+len(b)-1]
    rem=trim(w)
    assert rem==(0,) or len(rem)<len(b)
    return trim(q),rem

def gcd(a,b):
    a,b=modp(a),modp(b)
    while b!=(0,):
        a,b=b,moddiv(a,b)[1]
    assert a!=(0,)
    return modp(sc(pow(a[-1],-1,P),atom(a)).a)

def inverse_cubic(p):
    # Called only once, for the product of the two cubic remainders.
    a,b=c,moddiv(p,c)[1]
    t,u=(0,),(1,)
    while b!=(0,):
        q,r=moddiv(a,b)
        a,b=b,r
        t,u=u,modp(add(atom(t),mul(atom(q),atom(u)),-1).a)
    if len(a)!=1:
        return None,modp(sc(pow(a[-1],-1,P),atom(a)).a)
    w=modp(sc(pow(a[0],-1,P),atom(t)).a)
    w=moddiv(w,c)[1]
    assert len(w)<=3
    return w,(1,)

def cert(label,raw,expected=None):
    slots=SLOT_CAPS[label]
    assert len(raw.a)<=slots and raw.cap>=sum(map(abs,raw.a))
    q,r=moddiv(raw.a,c)
    assert len(c)==4 and len(r)<=3 and len(q)<=slots-3
    if expected is not None: assert r==expected,(label,r,expected)
    diff=add(raw,add(atom(r),mul(atom(c),atom(q))),-1)
    assert all(x%P==0 for x in diff.a),label
    carry=trim(x//P for x in diff.a)
    rhs=plus(atom(r),mul(atom(c),atom(q)),sc(P,atom(carry)))
    assert rhs.a==raw.a and len(carry)<=slots,label
    bound=raw.cap+rhs.cap
    bits=max(1,(2*bound).bit_length())
    assert bits<=BIT_CAPS[label] and 2*bound<1<<bits,(label,bits)
    assert at(raw.a,1<<bits)==at(rhs.a,1<<bits),label
    for x in point_set(slots):
        assert at(raw.a,x)==at(r,x)+at(c,x)*at(q,x)+P*at(carry,x),(label,x)
    return {"slots":[len(raw.a),4,len(q),len(carry)],"radix_bits":bits,
            "reflected_bound":bound,"raw_sha256":sha256(json.dumps(raw.a,separators=(",",":")).encode()).hexdigest(),
            "remainder":r,"quotient":q,"carry":carry,"integer_samples":point_set(slots)}

G=U**3*(U-1)**2*(U-2)
R2,R3,S=map(atom,(r2,r3,srem))
x=monomial(1)
x2=monomial(2)
one=atom((1,))
p0=monomial(1,1+U),one
p1=monomial(1,1+2*U),one
p2=mul(x,add(sc(G,R3),sc(3-U,R2))),R2
N=sc(-256,mul(x,S))
L0=add(sc(G,R3),sc(2-2*U,R2))
L1=add(sc(G,R3),sc(2-3*U,R2))
A=atom((10-4*U,15*U-42,30,-6*(1+U)))
Btrace=atom((-3*(10-4*U),-2*(15*U-42),-30))
y0,y1,y2=(add(z,a,-1) for a,z in (p0,p1,p2))
T=add(times(A,R2,y0,y1),mul(y2,add(mul(A,add(y0,y1)),times(Btrace,y0,y1))))
clock=times(L0,L1,T)
assert len(L0.a)<=3 and len(L1.a)<=3 and len(T.a)<=8

def scalar_openings(z,a,b):
    cut=z*(3-U)
    return ((z*(1+U),1),(z*(1+2*U),1),(z*G*b+cut*a,a))

def independent_clock(z):
    p=scalar_openings(z,at(r2,z),at(r3,z))
    Y=[b-a for a,b in p]
    Z=[b for a,b in p]
    a,b,d=1+U,U-4,5-2*U
    forward=-6*a*z**3+6*(a-b)*z**2+(3*b-6*d)*z+2*d
    neg_slope=-(6*(a-b)*z**2+2*(3*b-6*d)*z+6*d)
    trace=forward*sum(Y[i]*Y[j]*Z[3-i-j] for i,j in combinations(range(3),2))+neg_slope*prod(Y)
    x0,z0=p[0]
    x1,z1=p[1]
    x2,z2=p[2]
    assert x1*z0-x0*z1==z*U
    return x2*z0-x0*z2,x2*z1-x1*z2,trace

for z in point_set(SLOT_CAPS["clock"]):
    d0,d1,t=independent_clock(z)
    assert (d0,d1,t)==(z*at(L0.a,z),z*at(L1.a,z),at(T.a,z)),z
    assert z*z*at(clock.a,z)==d0*d1*t,z
clock_cert=cert("clock",clock)
clock_gcd=gcd(c,clock_cert["remainder"])

record={"scope":"Center zero only: two short gaps and y-squared trace; derivative scale; one factored five-mark word; no terminal incidence determinant, no Lean, no new root.",
        "source_pins":{**CANON,FINAL:FINAL_PIN},"prime":P,"orientation":U,"C":c,
        "slot_caps":SLOT_CAPS,"radix_bit_caps":BIT_CAPS,"clock":clock_cert,"clock_gcd":clock_gcd}

def emit(status,data=None):
    record["status"]=status
    if data is not None:
        enc=data.encode("utf-8")
        record["lean_data_file"]=OUTPUT_DATA
        record["lean_data_sha256"]=sha256(enc).hexdigest()
    receipt=(json.dumps(record,sort_keys=True,indent=2)+"\n").encode("utf-8")
    out.mkdir()
    with (out/"receipt.json").open("xb") as f: f.write(receipt)
    if data is not None:
        with (out/OUTPUT_DATA).open("xb") as f: f.write(enc)
    summary={k:{"slots":v["slots"],"radix_bits":v["radix_bits"],"remainder":v["remainder"]}
             for k,v in record.items() if k in SLOT_CAPS}
    print(json.dumps({"status":status,"receipt_sha256":sha256(receipt).hexdigest(),
                      "lean_data_sha256":record.get("lean_data_sha256"),"checks":summary,
                      "clock_gcd":clock_gcd,"word_gcd":record.get("word_gcd")},sort_keys=True))

if clock_gcd!=(1,):
    record["clock_component_gcds"]=[gcd(c,a.a) for a in (L0,L1,T)]
    emit("clock-nonunit")
    sys.exit(0)

# B uses the *original* center-zero cubic derivative. The signed
# two H0 lists are the primal and square-root components.
hre,him=qliteral(CENTER+"FactorChecked","actualH0")
cre,cim=qliteral(CENTER+"TensorFactor","centerZeroCubicQ")
assert (len(hre),len(him),len(cre),len(cim))==(28,28,4,3)
Fc=add(atom(cre),sc(U-1,atom(cim)))
assert modp(Fc.a)==modp(sc(290,atom(c)).a)
assert pow(2,46,P)*7**3%P==1001
assert (U*U-1-2*U)%P==0 and ((U-1)**2-2)%P==0
dFc=atom(tuple(i*value for i,value in enumerate(Fc.a) if i))
H=add(atom(hre),sc(U-1,atom(him)))
raw_b=sc(12*1001,times(monomial(6),dFc,H,R2))

def scalar_scale(z):
    derivative=6*(357-147*U)+84*(36*U-96)*z+3*2352*z*z
    h=at(hre,z)+(U-1)*at(him,z)
    return 12*1001*z**6*derivative*h*at(r2,z)

for z in point_set(SLOT_CAPS["scaleB"]):
    assert at(raw_b.a,z)==scalar_scale(z),z
scale_cert=cert("scaleB",raw_b)
record["scaleB"]=scale_cert
B=atom(scale_cert["remainder"])

c0=literal(CENTER+"Column0","column0Data")
c1=literal(CENTER+"Column1","column1Data")
c2=literal(CENTER+"Column2A","column2aData")
c3=literal(CENTER+"Column3","column3Data")
inputs=tuple(tuple(a) for a in (c0[0],c0[1],c1[0],c1[1],c2,c3[0],c3[1]))
assert tuple(map(len,inputs))==(10,9,10,9,7,7,6)
C0a,C0b,C1a,C1b,C2a,C3a,C3b=map(atom,inputs)
p3z=sc(-1,C3a)
p3a=plus(sc(5-U,mul(x,p3z)),sc(-1,mul(x2,C3b)),sc(G,mul(x,C2a)))
p3=p3a,p3z
Jbase=(-1,3,-3,1)
Jclock=(U-1,3-2*U,U-2,0)
w0=2*U**2*(U-1)
w1=-2*U*(2*U-1)*(U-2)
w2=2*(U-1)**2*(U-2)
Whead=(w0,w1,w2,0)
Whop=(-w0,w0-w1,w1-w2,w2)
pairs=tuple(combinations(range(4),2))
assert len(pairs)==6

def wedge(a,b,i,j): return a[i]*b[j]-a[j]*b[i]
def mass(j):
    assert 0<=j<=8
    return 40320//factorial(j)

pH=tuple(atom((-4*mass(i+5),8*mass(i+4),-4*mass(i+3))) for i in range(4))
pQ=tuple(atom((0,4*mass(i+4),-10*mass(i+3),8*mass(i+2),-2*mass(i+1))) for i in range(4))
L=atom((0,))
for i,j in pairs:
    k=mul(monomial(5-i-j),add(sc(4*wedge(Jbase,Jclock,i,j),R2),
                               sc(wedge(Whop,Whead,i,j),R3),-1))
    assert len(k.a)<=7
    L=add(L,mul(k,add(mul(pH[i],pQ[j]),mul(pH[j],pQ[i]),-1)))
assert len(L.a)<=13
Z=mul(N,add(mul(R2,C0a),mul(R3,C1a)))
Y=mul(N,add(mul(R2,C0b),mul(R3,C1b)))
p4=plus(mul(atom((1,-5)),Z),sc(-1,mul(x2,Y)),mul(B,L)),Z
deck=(p0,p1,p2,p3,p4)
assert all(max(len(p.a)-1 for p in row)<=cap for row,cap in zip(deck,(1,1,3,7,15)))
rr=[atom((mass(j+3),)) for j in range(6)]
for xx,zz in reversed(deck):
    rr=[add(sc(j+1,mul(zz,rr[j+1])),mul(xx,rr[j]),-1) for j in range(len(rr)-1)]
assert len(rr)==1
word=rr[0]

def rear_vectors(z,v):
    a0=2*z*z*v*v*(v-1)
    a1=-2*z*v*(2*v-1)*(v-2)
    a2=2*(v-1)**2*(v-2)
    return (a0,a1,a2,0),(-z*a0,a0-z*a1,a1-z*a2,a2)

def scalar_word(z):
    r,s=at(r2,z),at(r3,z)
    p=scalar_openings(z,r,s)
    ca0,cb0,ca1,cb1,ca2,ca3,cb3=(at(cs,z) for cs in inputs)
    z3=-ca3
    x3=(5-U)*z*z3-z*z*cb3+G*z*ca2
    Jb=(-z**3,3*z*z,-3*z,1)
    Jc=(z*z*(U-1),z*(3-2*U),U-2,0)
    Wd,Wp=rear_vectors(z,U)
    _,hop_zero=rear_vectors(z,0)
    Tm=tuple(tuple(mass(i+j+2)-z*mass(i+j+1) for j in range(4)) for i in range(4))
    hh=tuple(sum(Tm[i][j]*hop_zero[j] for j in range(4)) for i in range(4))
    qq=tuple(-2*z**3*(0-1)*v[0]+2*z*z*(2*0-3)*v[1]-2*z*(0-2)*v[2] for v in Tm)
    ell=sum((4*r*wedge(Jb,Jc,i,j)-s*wedge(Wp,Wd,i,j))*wedge(hh,qq,i,j) for i,j in pairs)
    n=-256*z*at(srem,z)
    z4=n*(r*ca0+s*ca1)
    y=n*(r*cb0+s*cb1)
    x4=(1-5*z)*z4-z*z*y+at(B.a,z)*ell
    p=(*p,(x3,z3),(x4,z4))
    # Independent full marked-word formula at initial index 0:
    # choose which of the five marks advances the moment.
    acc=0
    for k in range(6):
        for mask in combinations(range(5),k):
            acc+=(-1)**(5-k)*factorial(k)*mass(k+3)*prod(p[i][1 if i in mask else 0] for i in range(5))
    return ell,p,acc

for z in point_set(SLOT_CAPS["word"]):
    ell,p,acc=scalar_word(z)
    assert ell==at(L.a,z),z
    assert p==tuple(tuple(at(q.a,z) for q in row) for row in deck),z
    assert acc==at(word.a,z),z
word_cert=cert("word",word)
record["word"]=word_cert
record["input_column_slots"]=tuple(map(len,inputs))
record["word_gcd"]=gcd(c,word_cert["remainder"])
product=mul(atom(clock_cert["remainder"]),atom(word_cert["remainder"]))
inverse,gcd_product=inverse_cubic(product.a)
record["joint_gcd"]=gcd_product
if inverse is None:
    assert record["word_gcd"]==gcd_product
    emit("word-nonunit")
    sys.exit(0)
assert record["word_gcd"]==(1,) and gcd_product==(1,)
unit_cert=cert("unit",mul(atom(inverse),product),(1,))
record["unit"]=unit_cert
record["inverse"]=inverse
total=sum(len(record[k][t]) for k in ("clock","scaleB","word") for t in ("remainder","quotient","carry"))
total+=len(inverse)+len(unit_cert["quotient"])+len(unit_cert["carry"])
assert total<=170
record["generated_coefficients"]=total
for label in SLOT_CAPS: assert 0 < record[label]["radix_bits"] <= BIT_CAPS[label]

# Literal data only. The future proof module must check the identities
# with its linked source expressions and the actual root hypotheses.
lean=r'''module

public import RKCert.ReviewedNative.IntegerPolyRootReplay

@[expose] public section

/-! Generated exact integer witnesses. No theorem, ring or root
selection, model read, or nonvanishing claim here. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0TerminalData
open IntegerPolyRootReplay

'''
for label in ("clock","scaleB","word","unit"):
    p=record[label]
    lean+=f"def {label}Base : ℕ := 2^{p['radix_bits']}\n"
    keys=("quotient","carry") if label=="unit" else ("remainder","quotient","carry")
    for k in keys: lean+=f"def {label}{k.capitalize()} : ZP := {list(p[k])}\n"
lean+=f"def terminalInverse : ZP := {list(inverse)}\n"
lean+="\nend RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0TerminalData\n"
emit("pass",lean)
