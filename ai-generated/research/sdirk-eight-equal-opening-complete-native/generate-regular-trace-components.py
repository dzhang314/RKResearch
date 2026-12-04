"""Verify and emit the seven small literal tensor inputs to the trace."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
from flint import fmpz_mpoly_ctx

p = argparse.ArgumentParser(description=__doc__)
p.add_argument("deck", type=Path)
p.add_argument("out", type=Path)
a = p.parse_args()
raw = a.deck.read_bytes()
pin = sha256(raw).hexdigest()
assert pin == "018d3afadc1ed113139f7659f241bab0d007770c130ed92ce95bdc74257c5fcb"
tip, *deck = raw.decode().splitlines()
assert tip == "tip 960" and len(deck) == 961
ctx = fmpz_mpoly_ctx.get(("g","u")); g,u = ctx.gens()
v, bounds = [], []
for line in deck:
    op,_,row = line.partition(" ")
    if op == "atom":
        f = list(map(int,row.split(","))) if row else []
        data = ctx.from_dict({(i,0):c for i,c in enumerate(f) if c})
        b = max(0,len(f)-1),0,sum(map(abs,f))
    elif op == "open":
        data,b = u,(0,1,1)
    else:
        i,j = map(int,row.split())
        x,y = v[i],v[j]
        l,r = bounds[i],bounds[j]
        if op=="mul":
            data,b = x*y,(l[0]+r[0],l[1]+r[1],l[2]*r[2])
        else:
            assert op in ("add","sub")
            data = x+y if op=="add" else x-y
            b = max(l[0],r[0]),max(l[1],r[1]),l[2]+r[2]
    v.append(data);bounds.append(b)
components = [("J",705,"negativeJ"),("S",929,"negativeS"),("T",942,"negativeT"),
    ("Q0",379,"(negativeCubicCList.getD 0 (intC 0))"),
    ("Q1",712,"(negativeCubicCList.getD 1 (intC 0))"),
    ("Q2",937,"(negativeCubicCList.getD 2 (intC 0))"),
    ("Q3",953,"(negativeCubicCList.getD 3 (intC 0))")]
j,s,t,q0,q1,q2,q3 = [v[i] for _,i,_ in components]
s,t = s-2*j,t-s+j
assert v[-1] == 2*q0*j**3+q1*s*j**2+q2*(s**2-2*t*j)*j+q3*(s**3-3*s*t*j)
assert sum(len(v[i].to_dict())for _,i,_ in components)==1440

ns = "RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening"
header = f"""module

public import RKCert.ReviewedNative.BivariateCircuitSwap
public import RKCert.ReviewedNative.SDIRK8NegativeLiteralTraceCircuit

@[expose] public section
namespace {ns}

open IntegerPolyRootReplay IntegerPolyRootReplay.Kronecker
open RegularClock.KroneckerSource RegularClock.FrontClock.Split337
"""
def cols(F):
    d=F.to_dict()
    m,n=map(int,F.degrees())
    return [[int(d.get((i,j),0)) for j in range(n+1)] for i in range(m+1)]
tstr=lambda xs: "[\n  "+",\n  ".join(json.dumps(f,separators=(",",":")) for f in xs)+"]"
parts={}
src=header
for tag,index,old in components:
    exact = v[index]
    data = cols(exact)
    # swapCircuit adds at most one dummy g term to each atom, not to the
    # u-direction stride, so the u degree bound below remains valid.
    gg,uu,amp = bounds[index]
    stride=max(uu,int(exact.degrees()[1]))+4
    norm=2+max(amp.bit_length(),sum(abs(x)for c in data for x in c).bit_length())
    parts[tag]=dict(index=index,columns=data,syntactic_degree=[gg,uu],norm=norm,stride=stride)
    src+=f"""
def traceColumn{tag} : List ZP := {tstr(data)}

set_option maxRecDepth 4096 in
theorem traceColumn{tag}_checked : Kronecker.check {stride} (2^{norm})
    (tensorCircuit traceColumn{tag}) (swapCircuit {old})=true := by
  decide

theorem traceColumn{tag}_read {{R : Type*}} [CommRing R] [Nontrivial R] (g u : R) :
    Kronecker.value u g (tensorCircuit traceColumn{tag})=Kronecker.value g u {old} := by
  have h := of_check u g traceColumn{tag}_checked
  rwa [swapCircuit_read] at h
"""
(srcdir:=a.out).mkdir(exist_ok=True,parents=True)
(srcdir/"SDIRK8RegularNegativeTraceComponents.lean").write_text(src+f"\nend {ns}\n")
S=(json.dumps(dict(deck=pin,parts=parts),sort_keys=True,separators=(",",":"))+"\n").encode()
(srcdir/"component-data.json").write_bytes(S)
print("Seven exact literal trace components:",len(S),"bytes;",sha256(S).hexdigest())
