#!/usr/bin/env python3
"""Only the clipped shared b/c minors for the center-one residue cofactor stencils."""
import ast
from hashlib import sha256
from itertools import permutations
import json
from pathlib import Path
import sys

P, MOD, Z = 1031, (849, 677, 798), (0, 0, 0)
PAIRS = ((0,1),(0,2),(0,3),(1,2),(1,3),(2,3))
SIZES = (3,5,5,5,5,5)
R_WIDTHS = (5,5,3,3)
CAP = {"mul": 1600, "register_bits": 22, "pair_slots": 28, "cofactor_checks": 16, "output": 8192}
COUNT = {"mul":0,"register_bits":0}
D = "ai-generated/lean/RKCert/ReviewedNative"
F = "SDIRK8CleanOpeningArchive"
S = F+"VerticalCenter1I38"
LEAF = S+"ResidueCofactorCrossData"
NS = "RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical"
PINS = {
    S+"ResidueReplayData.lean": "3116750b82cfe10a67ee5638e7a8774834d444c096756a5e22aae087f5856383",
    S+"ResidueNormalizedWW.lean": "2bf5518ae0a0bb2e25ed2ba9204cdc446f0e1c9cb9d1fe525093243ff656b3cb",
    S+"ResidueCofactorClip.lean": "b95ed4baf1592bc5546ffbe19d190a00be1422554711f5bd90a0fc631f0996f0",
    "PolynomialFourColumnGuard.lean": "b2c374816b305e4b0b1c189a5a40b68edb2656eec9bcc4bc2dfcd073096059a6",
}


def req(x,why):
    if not x:
        raise ValueError(why)


def pinned(path,h):
    req(path.is_file() and path.stat().st_size<=32768,f"{path.name} size")
    b=path.read_bytes()
    req(sha256(b).hexdigest()==h,f"{path.name} pin")
    return b


def trunc(t):
    k=abs(t).bit_length()
    req(k<=CAP["register_bits"],"modular register")
    COUNT["register_bits"]=max(k,COUNT["register_bits"])
    return t%P


def times(a,b):
    COUNT["mul"]+=1
    req(COUNT["mul"]<=CAP["mul"],"multiply cap")
    c=[0]*5
    for i in range(3):
        for j in range(3):
            c[i+j]=trunc(c[i+j]+a[i]*b[j])
    for i in (4,3):
        for j in range(3):
            c[i+j-3]=trunc(c[i+j-3]-c[i]*MOD[j])
    return tuple(c[:3])


def plus(a,b):
    return tuple(trunc(x+y) for x,y in zip(a,b,strict=True))


def minus(a,b):
    return tuple(trunc(x-y) for x,y in zip(a,b,strict=True))


def conv(a,b,n):
    req(n in (3,5) and len(a)>=n and len(b)>=n, "window width")
    out=[Z]*n
    for i in range(n):
        for j in range(n-i):
            out[i+j]=plus(out[i+j],times(a[i],b[j]))
    return out


def mult3(a,b,c,n):
    # Associativity here is organized differently from the shared cross route.
    return conv(conv(a,b,n),c,n)


def slot(a):
    req(type(a) is tuple and len(a)==3 and all(type(x) is int and 0<=x<P for x in a),
        "canonical cubic")
    return a


def block(src,name,sig):
    start=f"def {name} : {sig} := "
    head, sep, tail=src.partition(start)
    req(bool(sep) and head.count(start)==0,"canonical declaration")
    code=tail.partition("\n\ndef ")[0].strip()
    req(len(code)<12000 and code.startswith("[") and code.endswith("]"),"literal list only")
    return ast.literal_eval(code)


def main():
    req(len(sys.argv)==3,"usage: replay.py <pinned checkout> <absent output>")
    repo,out=map(Path,sys.argv[1:])
    req(repo.is_dir() and not out.exists() and not out.is_symlink(),"fresh output")
    req(not out.resolve().is_relative_to(repo.resolve()),"output outside checkout")
    sources={p:pinned(repo/D/p,h) for p,h in PINS.items()}
    src=sources[S+"ResidueReplayData.lean"].decode()
    columns=block(src,"i38ResidueReplayColumns","List (List (List I38ResidueTriple))")
    stored=block(src,"i38ResidueReplayR","List (List I38ResidueTriple)")
    req(len(columns)==len(stored)==4,"four signed columns/cofactors")
    req(all(len(c)==3 and all(len(r)==5 for r in c) for c in columns),"column layout")
    req(tuple(map(len,stored))==R_WIDTHS,"cofactor width")
    columns=[[[slot(s) for s in v] for v in c] for c in columns]
    stored=[[slot(s) for s in r] for r in stored]
    W={}
    for (i,j),n in zip(PAIRS,SIZES,strict=True):
        p=conv(columns[i][1],columns[j][2],n)
        q=conv(columns[i][2],columns[j][1],n)
        W[i,j]=[minus(u,v) for u,v in zip(p,q,strict=True)]
    flags=tuple(permutations(range(3)))
    for row,n in enumerate(R_WIDTHS):
        i,j,k=(c for c in range(4) if c!=row)
        a=conv(columns[i][0],W[j,k],n)
        b=conv(columns[j][0],W[i,k],n)
        c=conv(columns[k][0],W[i,j],n)
        fact=[plus(minus(x,y),z) for x,y,z in zip(a,b,c,strict=True)]
        direct=[Z]*n
        for f in flags:
            seq=(columns[i][f[0]],columns[j][f[1]],columns[k][f[2]])
            sign=(-1)**sum(f[l]>f[r] for l in range(3) for r in range(l+1,3))
            x=mult3(*seq,n)
            direct=[(plus if sign==1 else minus)(s,t) for s,t in zip(direct,x,strict=True)]
        req(fact==direct,"independent signed three-column read")
        if row % 2:
            fact=[minus(Z,x) for x in fact]
        req(fact==stored[row],"prior literal signed cofactor")
    req(sum(map(len,W.values()))==CAP["pair_slots"],"28 fixed slots")
    lean=("module\n\npublic import RKCert.ReviewedNative."+S+"ResidueReplayData\n\n"+
          "@[expose] public section\n\n"+
          "/-! The six clipped modular pair-minor candidates, no equality asserted. -/\n"+
          f"namespace {NS}\n\n"+
          "def i38ResidueCofactorCross : List (List I38ResidueTriple) := [\n  "+
          ",\n  ".join(str(W[k]) for k in PAIRS)+f"]\n\nend {NS}\n").encode()
    order=f"{sha256(lean).hexdigest()}  {D}/{LEAF}.lean\n".encode()
    rec={"scope":"28 b/c polar coefficients, independent exact 16 signed cofactor cross-checks",
         "pairs":PAIRS,"widths":SIZES,"cofactor_widths":R_WIDTHS,"caps":CAP,"used":COUNT,
         "pins":PINS,"slots":[W[k] for k in PAIRS],"lean_sha256":sha256(lean).hexdigest(),
         "order_sha256":sha256(order).hexdigest(),
         "generator_sha256":sha256(Path(__file__).read_bytes()).hexdigest()}
    raw=(json.dumps(rec,indent=2,sort_keys=True)+"\n").encode()
    req(len(raw)<=CAP["output"] and len(lean)<=CAP["output"],"output cap")
    out.mkdir()
    (out/"receipt.json").write_bytes(raw)
    (out/(LEAF+".lean")).write_bytes(lean)
    (out/"order.sha256").write_bytes(order)
    print("28 clipped residue pair-minor slots pass; receipt "+sha256(raw).hexdigest())


if __name__=="__main__":
    main()
