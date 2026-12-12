#!/usr/bin/env python3
"""Isolated W/W strict projection bank, only normalized column 3.a in degrees 0–2."""
from hashlib import sha256
from itertools import combinations
from math import factorial
from pathlib import Path
from types import ModuleType
import json
import sys

BASE="f34fadbc7edfdb519a61a1b36d6434ad03763b00"
HELPER="ai-generated/research/sdirk8-center-one-b2-initial-q-exact-pilot/exact-b2-initial-q.py"
HSHA="6acdbbbe51d151f910c9f2eb0140847c2c1939a7edbcbd45cf026ce07d7875eb"
B2FILE="ai-generated/research/sdirk8-center-one-b2-initial-q-exact-pilot/receipt.json"
B2SHA="b1505eeff6856de08be1d73e7f7162cd0b8f02dab213ff644b7a4b4d4db7723d"
WSHA="c9b8821389d290e451c46a89d39d6fb435d03f9a0ce5df82d8e3ebfc056e1aba"
DSHA="c74c66c020bcc3220684e79d6ead137d87d1f99b1b17a74d8d821a30813617d1"
SOURCE="ai-generated/lean/RKCert/ReviewedNative"
PINS={
 "SDIRK8CleanOpeningArchiveVerticalCenter1I38ProjectionExpr.lean":"6feb809601ed7886a86fc18e6a7b4d85466cb0dbd5a6d01eed664c3ebb649808",
 "SDIRK8CleanOpeningArchiveVerticalCenter1I38NormalizedExpr.lean":"6fc3911266227785183b2ce34983cd54d64909701159b855fbdef579c5934351",
 "SDIRK8CleanOpeningArchiveVerticalCenter1I38FivePathInputs.lean":"f3845841ca5ee780d7b984503fb1b5e0010fbbf749fac4b33c61f0e52d2d7968",
 "SDIRK8CleanOpeningArchiveVerticalCenter1I38FiveData.lean":"189093d276f5b987d35bcb07178031fff351e22b4047d0888fd96137763408a4",
 "SDIRK8CleanOpeningArchiveHistoricalMomentTables.lean":"0303b6972eb3a036c9a71a0de67df941563b67d51c45d98b44fb7a55bc17bcf8",
}
CAP=200
MAX_BITS=4096
MAX_MUL=3500
B=None


def req(ok,msg):
    if not ok:
        raise ValueError(msg)


def check(path,pin,cap):
    req(path.is_file() and path.stat().st_size<=cap,f"{path.name}: size")
    data=path.read_bytes()
    req(sha256(data).hexdigest()==pin,f"{path.name}: SHA")
    return data


def zero():
    return B.E(B.ZERO)


class T:
    __slots__=("a",)
    def __init__(self,a):
        self.a=tuple(a)
        req(len(self.a)==3,"three temporal slots")
    def __add__(self,y):
        return T(x+v for x,v in zip(self.a,y.a,strict=True))
    def __neg__(self):
        return T(-x for x in self.a)
    def __sub__(self,y):
        return self+(-y)
    def __mul__(self,y):
        return T(sum_e(self.a[j]*y.a[k-j] for j in range(k+1)) for k in range(3))
    def __pow__(self,n):
        req(n in (0,1,2,3),"small power")
        a=lit(1)
        for _ in range(n):
            a=a*self
        return a


def sum_e(xs):
    s=zero()
    for x in xs:
        s=s+x
    return s


def lit(n):
    return T((B.el(n),zero(),zero()))


def const(e):
    return T((e,zero(),zero()))


def decode(v):
    raw=tuple(int(x) for x in v["numerator"])
    req(len(raw)==6 and all(abs(x).bit_length()<=2048 for x in raw),"literal scale width")
    return B.E(raw,v["exponent"])


def main():
    global B
    req(len(sys.argv)==5,"usage: exact-ww-strict-bank.py <repo> <witness> <d-receipt> <absent-output>")
    repo,witness,d_receipt,out=map(Path,sys.argv[1:])
    req(repo.is_dir() and not out.exists() and not out.is_symlink(),"fresh output")
    req(not out.resolve().is_relative_to(repo.resolve()),"outside checkout")
    for f,pin in PINS.items():
        check(repo/SOURCE/f,pin,65536)
    rec=json.loads(check(witness,WSHA,2*1024**2))
    drec=json.loads(check(d_receipt,DSHA,65536))
    b2rec=json.loads(check(repo/B2FILE,B2SHA,65536))
    req(rec["low_degrees_nonzero"]==[] and drec["gcd"]==[1],"prior witness and unit packet")
    buf=check(repo/HELPER,HSHA,65536)
    B=ModuleType("pinned_i38_strict_bank")
    B.__file__=str(repo/HELPER)
    sys.modules[B.__name__]=B
    exec(compile(buf,B.__file__,"exec"),B.__dict__)
    req(B.D==1470,"common scale")
    B.CUBIC=((1470**2*268,-1470**2*111),(-1470*1785,1470*735),(2880,-1080))
    B.MAX_D_POWER,B.MAX_BITS,B.MAX_MUL=CAP,MAX_BITS,MAX_MUL
    B.POW=tuple(1470**i for i in range(CAP+1))
    d=decode(rec["raw_D"])
    req(d.e==47 and drec["scale_exponent"]==47,"d scale exponent")
    b2=decode(b2rec["B2"])
    req(b2.e==142,"prior B₂ scale exponent")
    g2=d*b2
    req(B.slot(g2)==rec["candidate_G"][2],"exact G₂ witness slot and exponent")
    G=T(tuple(decode(v) for v in rec["candidate_G"][:2])+(g2,))
    U=const(B.E(B.U))
    V=T((B.el(1),d**2,zero()))
    B.jl=lit

    def wlegs(u):
        h=(lit(2)*G**2*u**2*(u-lit(1)),
           -lit(2)*G*u*(lit(2)*u-lit(1))*(u-lit(2)),
           lit(2)*(u-lit(1))**2*(u-lit(2)),lit(0))
        return ((-G*h[0],h[0]-G*h[1],h[1]-G*h[2],h[2]),h)

    f,p=wlegs(U),wlegs(V)
    mass=tuple(40320//factorial(i) for i in range(9))
    K=tuple(tuple(lit(mass[i+j+2])-G*lit(mass[i+j+1]) for j in range(4)) for i in range(4))
    bank=tuple(tuple(B.jdot(f[idx],(K[k][j] for k in range(4))) for j in range(4)) for idx in range(2))
    tab=tuple(tuple(B.jdot(p[i],bank[j]) for j in range(2)) for i in range(2))
    y=tab[0][0]*tab[1][1]-tab[0][1]*tab[1][0]
    support=tuple(combinations(range(4),2))
    t=lit(0)
    for i,j in support:
        a=f[0][i]*f[1][j]-f[0][j]*f[1][i]
        for k,l in support:
            b=p[0][k]*p[1][l]-p[0][l]*p[1][k]
            t=t+a*b*(K[i][k]*K[j][l]-K[i][l]*K[j][k])
    req(all(B.equal(a,b,CAP) for a,b in zip(y.a,t.a,strict=True)),"independent literal exterior agreement")
    serial=lambda x:[B.slot(s) for s in x.a]
    report={"baseline":BASE,"source_pins":PINS,"prior_witness":WSHA,"d_receipt":DSHA,
            "helper":HSHA,"prior_b2_receipt":B2SHA,"generator_sha256":sha256(Path(__file__).read_bytes()).hexdigest(),
            "bank":[list(map(serial,row)) for row in bank],
            "table":[list(map(serial,row)) for row in tab],"c3a":serial(y),
            "scope":"one W/W strict projection only, degree 0 to 2, bank order front Bool then rear Fin4",
            "arithmetic":B.COUNT,"caps":{"pow":CAP,"bits":MAX_BITS,"model_mul":MAX_MUL}}
    data=(json.dumps(report,indent=2,sort_keys=True)+"\n").encode()
    req(len(data)<=192*1024,"small evidence cap")
    out.mkdir()
    (out/"receipt.json").write_bytes(data)
    print("literal C3.a width 3: shared table matches exterior contraction")


if __name__=="__main__":
    main()
