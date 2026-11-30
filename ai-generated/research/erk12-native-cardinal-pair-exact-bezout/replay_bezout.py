"""Verify the exact integer identity without SymPy or modular sampling."""
import json
from pathlib import Path
d = json.loads(Path(__file__).with_name("bezout-data.json").read_text())
def p(seq):
    return {(i,j):a for i,j,a in seq if a}
def add(*xs):
    r = {}
    for x in xs:
        for ij,a in x.items():
            r[ij] = r.get(ij,0)+a
    return {ij:a for ij,a in r.items() if a}
def mul(x,y):
    r = {}
    for (i,j),a in x.items():
        for (k,l),b in y.items():
            ij = (i+k,j+l)
            r[ij] = r.get(ij,0)+a*b
    return {ij:a for ij,a in r.items() if a}
def ds(v):
    return p((i,0,a) if v=="s" else (0,i,a)
             for i,a in enumerate([-132**4,20*132**3,-120*132**2,300*132,-330,1]))
def qs():
    result = [[1]]
    for a in [-330,300*132,-120*132**2,20*132**3]:
        result.append([a,*result[-1]])
    return result[::-1]
h = p((i,j,c*a) for j,(c,row) in enumerate(zip([30,20,15,12,10],qs()))
      for i,a in enumerate(row))
assert int(d["target"])>0
out=add(mul(h,p(d["U"])),mul(ds("s"),p(d["V"])),mul(ds("t"),p(d["W"])))
assert out=={(0,0):d["target"]}
print("Exact positive cleared denominator identity verified:",d["target"])
