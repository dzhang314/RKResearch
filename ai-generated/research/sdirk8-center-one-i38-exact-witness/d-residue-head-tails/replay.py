#!/usr/bin/env python3
"""Only the two short rear word windows in the already pinned residue model."""
from hashlib import sha256
from math import factorial
from pathlib import Path
import json
import sys

P, C = 1031, (849, 677, 798)
A, Z, ONE = (0, 876, 0), (0, 0, 0), (1, 0, 0)
ORD = ((1, 2), (0, 2), (0, 1))
LIMIT = {"multiplies": 900, "bits": 22, "reads": 14, "receipt_bytes": 16384}
N = {"multiplies": 0, "bits": 0}
DATA = "3116750b82cfe10a67ee5638e7a8774834d444c096756a5e22aae087f5856383"
INPUT = "fa7e93e6de59bc8bd51f1d186446fcf7860046b0832db48e3ea7e1c0563d6c02"
D = "ai-generated/lean/RKCert/ReviewedNative"
F = "SDIRK8CleanOpeningArchive"
PK = "ai-generated/research/sdirk8-center-one-i38-exact-witness/d-residue-replay"
PINS = {
    F+"Q0Factor.lean": "e95abbc41e3f05854fdb911efea42de77dc48349b94f4903ca89883bbeb45283",
    F+"HistoricalOrdinaryRows.lean": "6da3899ced28714d85fb803856f7b87b6e73773243bbdd5a5acd97bfa9a66b3d",
    F+"HistoricalWordDual.lean": "4806709fdad8cc097ed158aa8ea45a1bcd45226dd9d5002bb726e16d7e8f3d56",
    F+"VerticalCenter1I38FourthWordHead.lean": "b3c6be683deb0eda7db2774e172caab211f8870cceffc4a8a9b2cfc43c8d30d9",
    F+"VerticalCenter1I38ResidueReplayData.lean": DATA,
}
LEAF = F+"VerticalCenter1I38ResidueHeadTailData"
NS = "RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical"


def need(x, m):
    if not x:
        raise ValueError(m)


def pin(path, digest, max_bytes):
    need(path.is_file() and path.stat().st_size <= max_bytes, f"{path.name}: size")
    b = path.read_bytes()
    need(sha256(b).hexdigest() == digest, f"{path.name}: SHA256")
    return b


def m(z):
    b = abs(z).bit_length()
    need(b <= LIMIT["bits"], "modular register")
    N["bits"] = max(N["bits"], b)
    return z % P


def add(a, b):
    return tuple(m(x+y) for x, y in zip(a,b,strict=True))


def sub(a, b):
    return tuple(m(x-y) for x, y in zip(a,b,strict=True))


def sc(k, a):
    return tuple(m((k%P)*x) for x in a)


def mul(a, b):
    N["multiplies"] += 1
    need(N["multiplies"] <= LIMIT["multiplies"], "model multiply cap")
    z = [0]*5
    for i in range(3):
        for j in range(3):
            z[i+j] = m(z[i+j]+a[i]*b[j])
    for i in (4,3):
        for j, c in enumerate(C):
            z[i-3+j] = m(z[i-3+j]-z[i]*c)
    return tuple(z[:3])


def base(j):
    need(0 <= j <= 5, "mass slot")
    return sc(2*(40320//factorial(j+2)), A)


def short(o, j, s):
    if o is None:
        return sub(s[j+1], mul(A,s[j]))
    x,z = o
    return sub(sc(j+1,mul(z,s[j+1])),mul(x,s[j]))


def backward(word, j):
    need(len(word) in (2,3) and 0 <= j <= 5-len(word), "bounded suffix")
    s = [Z]*j+[base(i) for i in range(j,j+len(word)+1)]
    for o in reversed(word):
        s = [Z]*j+[short(o,i,s) for i in range(j,len(s)-1)]
    return s[j]


def forward(word, j):
    v = [ONE]
    for o in word:
        new = [Z]*(len(v)+1)
        for k, t in enumerate(v):
            if o is None:
                up, down = t,mul(A,t)
            else:
                x,z = o
                up, down = sc(j+k+1,mul(z,t)),mul(x,t)
            new[k]=sub(new[k],down)
            new[k+1]=add(new[k+1],up)
        v = new
    s=Z
    for k,t in enumerate(v):
        s=add(s,mul(t,base(j+k)))
    return s


def slot(c):
    need(type(c) is list and len(c)==3 and all(type(n) is int and 0<=n<P for n in c),
         "canonical cubic slot")
    return tuple(c)


def show(xs):
    return "["+", ".join("("+", ".join(map(str,p))+")" for p in xs)+"]"


def main():
    need(len(sys.argv)==3, "usage: replay.py <pinned checkout> <absent output>")
    repo,out=map(Path,sys.argv[1:])
    need(repo.is_dir() and not out.exists() and not out.is_symlink(), "fresh output")
    need(not out.resolve().is_relative_to(repo.resolve()), "output outside checkout")
    for p,h in PINS.items():
        pin(repo/D/p,h,65536)
    r=json.loads(pin(repo/PK/"receipt.json",INPUT,LIMIT["receipt_bytes"]))
    need(r["field"]==P and r["opening"]==559 and r["monic_cubic"]==[*C,1]
         and r["lean_sha256"]==DATA, "prior actual residue schema")
    deck=tuple(tuple(slot(p) for p in row) for row in r["deck"])
    need(len(deck)==6 and all(len(p)==2 for p in deck), "literal six-pair deck")
    p3,p4,p5=deck[3:]
    values={}
    for mode,term in (("E",p5),("O",None)):
        tail=tuple(backward((p4,term),j) for j in range(4))
        suf=tuple(short(p3,j,tail) for j in range(3))
        need(tail==tuple(forward((p4,term),j) for j in range(4)), "two-step duality")
        need(suf==tuple(forward((p3,p4,term),j) for j in range(3)), "three-step duality")
        values[mode]=(tail,suf)
        # A check on orientation of the existing E/O data, not a second long word evaluator.
        for i,(k,l) in enumerate(ORD):
            x,z=deck[i]
            xk,zk=deck[k]
            xl,zl=deck[l]
            r0=mul(mul(xk,xl),suf[0])
            r1=mul(add(mul(zk,xl),mul(xk,zl)),suf[1])
            r2=sc(2,mul(mul(zk,zl),suf[2]))
            lead=mul(A,z) if mode=="E" else sub(mul(x,p5[1]),mul(z,p5[0]))
            need(mul(lead,add(sub(r0,r1),r2))==slot(r[mode][i]),"existing signed ordinary read")
    need(sum(len(x) for y in values.values() for x in y)==LIMIT["reads"],"14 fixed slots")
    blob=("module\n\n"+
          "public import RKCert.ReviewedNative."+F+"VerticalCenter1I38ResidueReplayData\n\n"+
          "@[expose] public section\n\n"+
          "/-! Four-slot rear and three-slot suffix candidates for each literal terminal. -/\n"+
          f"namespace {NS}\n\n")
    for mode in ("E","O"):
        for tag,v in zip(("Tail","Suffix"),values[mode],strict=True):
            blob+=f"def i38ResidueHead{tag}{mode} : List I38ResidueTriple := {show(v)}\n\n"
    lean=(blob+f"end {NS}\n").encode()
    order=f"{sha256(lean).hexdigest()}  {D}/{LEAF}.lean\n".encode()
    o={"scope":"14 scalar rear-word slots only, independence by forward divided monomial read",
       "prior_receipt_sha256":INPUT,"data_sha256":DATA,"pins":PINS,"checked":values,"counts":N,
       "limits":LIMIT,"generator_sha256":sha256(Path(__file__).read_bytes()).hexdigest(),
       "lean_sha256":sha256(lean).hexdigest(),"order_sha256":sha256(order).hexdigest()}
    receipt=(json.dumps(o,indent=2,sort_keys=True)+"\n").encode()
    need(len(receipt)<=8192 and len(lean)<=8192,"bounded output")
    out.mkdir()
    (out/(LEAF+".lean")).write_bytes(lean)
    (out/"receipt.json").write_bytes(receipt)
    (out/"order.sha256").write_bytes(order)
    print("14 oriented rear word slots match; receipt "+sha256(receipt).hexdigest())


if __name__=="__main__":
    main()
