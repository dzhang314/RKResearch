#!/usr/bin/env python3
"""Only the paid center-one R2 residue versus the unscaled oriented cubic."""
from hashlib import sha256
from pathlib import Path
import ast
import json
import re
import sys

BASE = "30b1cc4f9efef0878c8fff62ed31d7bff35c3581"
DIR = "ai-generated/lean/RKCert/ReviewedNative"
PREFIX = "SDIRK8CleanOpeningArchiveVerticalCenter1"
PINS = {
    "RawR2Residue":"2eee144f3ad046fdc4dec92d62e807ea357706666503c3c6df7cead8609dfe99",
    "CubicLift":"f9a9c030d347cbc228fc7718d29fe54f5eb807e08b8cd9134b48f63a77914481",
    "TensorFactor":"31ad2fa8d4e5893d4ff88dc7ed1891e553e8574fa185df8e55086747bc36f4c2",
}
READER_SHA = "88514ca94f7f685c46e352ff1085281c23a74136333cecf588706c9c83f82400"
P = 1031
C = [904,900,30,1]
BASE_RADIX = 4294967296
STATS = {"register_bits":0,"scalar_mults":0,"division_updates":0,"euclid_steps":0}
SLOT_CAP, BITS, MUL_CAP = 25, 24, 1024


def need(ok,msg):
    if not ok:
        raise ValueError(msg)


def pin(path,h):
    need(path.is_file() and path.stat().st_size<=65536,f"{path.name}: size")
    b=path.read_bytes()
    need(sha256(b).hexdigest()==h,f"{path.name}: SHA")
    return b


def reg(z):
    bits=abs(z).bit_length()
    need(bits<=BITS,"exact integer register cap")
    STATS["register_bits"]=max(STATS["register_bits"],bits)
    return z


def mul(x,y):
    STATS["scalar_mults"]+=1
    need(STATS["scalar_mults"]<=MUL_CAP,"scalar multiplication cap")
    return reg(x*y)


def trim(v):
    w=list(v)
    need(len(w)<=SLOT_CAP,"polynomial slot cap")
    while w and w[-1]==0:
        w.pop()
    return w


def mod(v):
    return trim(z%P for z in v)


def add(a,b,sgn=1):
    return trim(reg((a[i] if i<len(a) else 0)+sgn*(b[i] if i<len(b) else 0))
                for i in range(max(len(a),len(b))))


def product(a,b):
    if not a or not b:
        return []
    c=[0]*(len(a)+len(b)-1)
    need(len(c)<=SLOT_CAP,"product slot cap")
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]=reg(c[i+j]+mul(x,y))
    return trim(c)


def divide(a,b):
    need(bool(b) and 0<b[-1]<P,"divisor leading coefficient")
    a=mod(a)
    q=[0]*max(0,1+len(a)-len(b))
    inv=pow(b[-1],-1,P)
    while len(a)>=len(b):
        j=len(a)-len(b)
        z=mul(a[-1],inv)%P
        q[j]=z
        STATS["division_updates"]+=1
        need(STATS["division_updates"]<=32,"bounded monic/Euclid division")
        for i,c in enumerate(b):
            a[i+j]=(a[i+j]-mul(z,c))%P
        a=trim(a)
    return trim(q),a


def horner_reduce(a):
    z=[]
    for t in reversed(a):
        w=[t]+z
        if len(w)==4:
            k=w.pop()
            w=[reg(n-mul(k,c)) for n,c in zip(w,C[:3],strict=True)]
        z=mod(w)
    return z


def egcd(c,r):
    a,b=c,r
    f,g=[1],[]
    h,k=[],[1]
    while b:
        STATS["euclid_steps"]+=1
        need(STATS["euclid_steps"]<=3,"cubic Euclid cap")
        q,t=divide(a,b)
        a,b=b,t
        f,g=g,mod(add(f,product(q,g),-1))
        h,k=k,mod(add(h,product(q,k),-1))
    need(bool(a),"nonzero gcd")
    z=pow(a[-1],-1,P)
    return mod(mul(z,v) for v in a),mod(mul(z,v) for v in h),mod(mul(z,v) for v in f)


def carry(value):
    need(all(z%P==0 for z in value),"every signed carry divisible by prime")
    q=trim(z//P for z in value)
    need([mul(P,z) for z in q]==value,"independent exact signed carry restoration")
    return q


def lean_data(q,r,c,inv,m,ic):
    body=f"""module

public import RKCert.ReviewedNative.{PREFIX}I38RearR2Read

@[expose] public section

/-! The existing center-one R2 residue is a unit at the
oriented unscaled cubic, by two small signed packed checks. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open NormalizedTable IntegerPolyRootReplay IntegerPolyRootReplay.Packing
open VerticalCenter1Model (centerOneCubic)
open VerticalCenter1Sparse (centerOneR2Residue)

private def rearQuotient : ZP := {q}
private def rearRemainder : ZP := {r}
private def rearCarry : ZP := {c}
private def rearInverse : ZP := {inv}
private def rearCubicMultiplier : ZP := {m}
private def rearInverseCarry : ZP := {ic}

private theorem i38_rear_R2_read_check :
    equalCheck {BASE_RADIX} (.atom centerOneR2Residue)
      (i38RearR2RemainderRHS rearQuotient rearRemainder rearCarry)=true := by decide

private theorem i38_rear_R2_id_check :
    equalCheck {BASE_RADIX} (i38RearR2BezoutLHS rearRemainder rearInverse rearCubicMultiplier)
      (i38RearR2BezoutRHS rearInverseCarry)=true := by decide

theorem i38_center_one_rear_R2_unit {{R : Type*}} [CommRing R] [IsLocalRing R]
    (f : PointField→+*IsLocalRing.ResidueField R) (a u : R)
    (orientation : IsLocalRing.residue R u=559) (root : centerOneCubic u a=0) :
    IsUnit (archiveRawNormalizedR a u (1:R) 2) :=
  i38_center_one_rear_R2_unit_of_checks f a u orientation root {BASE_RADIX}
    rearQuotient rearRemainder rearCarry rearInverse rearCubicMultiplier rearInverseCarry
    i38_rear_R2_read_check i38_rear_R2_id_check

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
"""
    return body.encode()


def main():
    need(len(sys.argv)==3,"usage: center1-rear-r2-unit.py <checkout> <absent-output>")
    repo,out=map(Path,sys.argv[1:])
    need(repo.is_dir() and not out.exists() and not out.is_symlink(),"fresh output")
    need(not out.resolve().is_relative_to(repo.resolve()),"outside checkout")
    src={k:pin(repo/DIR/(PREFIX+k+".lean"),v) for k,v in PINS.items()}
    text=src["RawR2Residue"].decode()
    key="def centerOneR2Residue : ZP := "
    need(text.count(key)==1,"unique published R2 data")
    atom=text.split(key,1)[1].splitlines()[0]
    need(len(atom)<=128 and re.fullmatch(r"\[[0-9, ]+\]",atom),"small published array")
    a=ast.literal_eval(atom)
    need(type(a) is list and len(a)==25 and a[-1] and all(type(c) is int and 0<=c<P for c in a),
         "exact 25 residue slots")
    u=559
    # Exact source cubic coefficients, in unscaled g. Check both
    # the monic scale and its inverse before doing any reduction.
    raw=[111*u-268,5*(357-147*u),30*(36*u-96),1470]
    need(mod(raw)==mod(mul(439,v) for v in C) and mul(439,876)%P==1,"oriented scale")
    quotient,rem=divide(a,C)
    need(len(quotient)<=22 and len(rem)<=3 and rem==horner_reduce(a),"independent cubic remainder")
    c=carry(add(a,add(product(C,quotient),rem),-1))
    gcd,inv,mult=egcd(C,rem)
    meta={"baseline":BASE,"inputs":PINS,"reader_sha256":READER_SHA,
          "generator_sha256":sha256(Path(__file__).read_bytes()).hexdigest(),
          "scope":"actual R2 residue unscaled g on center-one cubic only","prime":P,"monic":C,
          "quotient":quotient,"remainder":rem,"read_carry":c,"gcd":gcd,"arithmetic":STATS,
          "caps":{"slots":SLOT_CAP,"register_bits":BITS,"scalar_mults":MUL_CAP}}
    if gcd==[1]:
        ci=carry(add(add(product(rem,inv),product(C,mult)),[1],-1))
        need(len(inv)<=3 and len(mult)<=2 and len(ci)<=5,"short signed Bezout")
        source=lean_data(quotient,rem,c,inv,mult,ci)
        name=PREFIX+"I38RearR2Unit.lean"
        h=sha256(source).hexdigest()
        order=f"{h}  {DIR}/{name}\n".encode()
        meta.update(inverse=inv,cubic_multiplier=mult,inverse_carry=ci,source_sha256=h,
                    order_sha256=sha256(order).hexdigest(),unit=True)
    else:
        meta.update(unit=False)
    data=(json.dumps(meta,indent=2,sort_keys=True)+"\n").encode()
    need(len(data)<=8192,"short metadata receipt")
    out.mkdir()
    if gcd==[1]:
        need(len(source)<=8192,"short Lean leaf")
        (out/name).write_bytes(source)
        (out/"source.order").write_bytes(order)
    (out/"receipt.json").write_bytes(data)
    print(f"actual center-one R2 at oriented cubic: unit={gcd==[1]} gcd={gcd} receipt={sha256(data).hexdigest()}")


if __name__=="__main__":
    main()
