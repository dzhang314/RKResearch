"""Rebuild the small same-side midpoint Bezout identity from public integer word cells."""
import argparse
import ast
from collections import defaultdict
from hashlib import sha256
import json
from math import lcm
from pathlib import Path
import re
from flint import fmpz_mpoly_ctx, fmpz_poly, fmpq_mat, nmod_mat, nmod_poly

p = argparse.ArgumentParser(description=__doc__)
p.add_argument("--native", type=Path, required=True)
p.add_argument("--output", type=Path, required=True)
p.add_argument("--lean-data", type=Path)
a = p.parse_args()
Z = fmpz_mpoly_ctx.get(("g","u"))
g,u = Z.gens()
pins = {}

def read(name):
    raw = (a.native/name).read_bytes()
    pins[name] = sha256(raw).hexdigest()
    return raw.decode()

def eval_at(f,x):
    z=0
    for c in reversed(f):
        z=z*x+c
    return z

def word(tag):
    s=read("SDIRK8MarkedCell"+tag+"Data.lean")
    cells=[(int(j),int(i),ast.literal_eval(t)) for j,i,t in
           re.findall(r"^  \| (\d),(\d)=>(\[[^\n]*\])$",s,re.M)]
    assert len(cells)==16 and {(j,i) for j,i,_ in cells}=={(j,i) for j in range(4) for i in range(4)}
    return sum(eval_at(t,g)*u**(i+j) for j,i,t in cells)

C=read("SDIRK8Split337SaturationData.lean")
rows=ast.literal_eval(C.split("def carrierData : List ZP :=",1)[1].splitlines()[0].strip())
D=eval_at([eval_at(t,g)for t in rows],u)
N=2*word("CNN")-word("NN")
M=4*(word("CCN")+word("CNC"))-6*word("CN")-2*word("NC")+2*word("N")
assert N.content()==2 and M.content()==4
polys=[D,N//2,M//4]
assert [f.degrees()for f in polys]==[(7,6),(5,6),(5,6)]
assert [len(f.to_dict())for f in polys]==[46,32,32]

def univariate(f):
    terms=f.to_dict()
    assert all(j==0 for i,j in terms)
    return fmpz_poly([terms.get((i,0),0)for i in range(f.degrees()[0]+1)])

proj=[univariate(D.resultant(f,1))for f in polys[1:]]
assert all(f.degree()==54 for f in proj)
gc=proj[0].gcd(proj[1])
assert gc//gc.content()==fmpz_poly([0]*12+[1])
for prime in (337,1009,1013,9437):
    f=[nmod_poly(list(map(int,v)),prime)for v in proj]
    assert all(v.degree()==54 for v in f)
    assert f[0].gcd(f[1])==nmod_poly([0]*12+[1],prime)

def mon(d):
    return [(i,j) for i in range(d+1)for j in range(d+1-i)]

prime=337
degree=22
terms=mon(degree)
idx={k:i for i,k in enumerate(terms)}
deg=lambda f:max(i+j for i,j in f.to_dict())
columns=[(s,i,j)for s,v in enumerate(polys)for i,j in mon(degree-deg(v))]
A=[[0]*len(columns)for _ in terms]
b=[int(j==idx[4,0])for j in range(len(terms))]
for t,(s,i,j) in enumerate(columns):
    for (k,l),e in polys[s].to_dict().items():
        A[idx[k+i,l+j]][t]=int(e)
r,rank=nmod_mat(len(terms),len(columns)+1,[n%prime for row,q in zip(A,b)for n in (*row,q)],prime).rref()
pc=[next(j for j in range(r.ncols())if r[i,j])for i in range(rank)]
assert len(pc)==202 and pc[-1]<len(columns)
s,rank2=nmod_mat(len(pc),len(terms),[A[i][j]%prime for j in pc for i in range(len(terms))],prime).rref()
assert rank2==len(pc)
pr=[next(j for j in range(s.ncols())if s[i,j])for i in range(rank2)]
V=fmpq_mat(rank,rank,[A[i][j]for i in pr for j in pc])
x=V.solve(fmpq_mat(rank,1,[b[i]for i in pr]),algorithm='dixon')
assert all(sum(A[i][j]*x[t,0]for t,j in enumerate(pc))==b[i]for i in range(len(terms)))
scale=lcm(*(int(x[i,0].denominator)for i in range(rank)))
assert scale>0
coeffs=[sum((int(scale*x[k,0])*g**i*u**j for k,t in enumerate(pc)
             for r,i,j in [columns[t]]if r==s),0*g)for s in range(3)]
assert sum(b*f for b,f in zip(coeffs,polys))==scale*g**4
actual=defaultdict(int)
for w,f in zip(coeffs,polys):
    for (i,j),c in w.to_dict().items():
        for (k,l),d in f.to_dict().items():
            actual[i+k,j+l]+=int(c)*int(d)
assert {k:v for k,v in actual.items()if v}=={(4,0):scale}
size=lambda f:sum(abs(int(x))for x in f.coeffs())
bound=sum(size(w)*size(f)for w,f in zip(coeffs,polys))+scale
full=(sum(b*f for b,f in zip(coeffs,polys))-scale*g**4)
assert full.is_zero() and bound.bit_length()==171
stride=1+max(w.degrees()[0]+f.degrees()[0]for w,f in zip(coeffs,polys))
assert stride==13 and [len(w.to_dict())for w in coeffs]==[41,59,52]
enc=lambda f:[[int(i),int(j),int(c)]for (i,j),c in sorted(f.to_dict().items())]
body=json.dumps(dict(source_pins=pins,rows=list(map(enc,polys)),multipliers=list(map(enc,coeffs)),
                     right_scale=scale,right_diagonal_power=4,diagonal_stride=int(stride),
                     total_degree=degree,signed_L1_bound=bound),sort_keys=True,separators=(",",":"))+"\n"
a.output.write_text(body)
if a.lean_data:
    def asc(f):
        i,j=f.degrees()
        v=f.to_dict()
        return str([[int(v.get((x,y),0))for x in range(i+1)]for y in range(j+1)]).replace(" ","")
    lean='''module

public import RKCert.ReviewedNative.SDIRK8Split337SaturationData

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.Accelerator
open IntegerPolyRootReplay

'''
    for name,f in zip(("firstData","secondData","carrierFactor","firstFactor","secondFactor"),polys[1:]+coeffs):
        lean+=f"def {name} : List ZP := {asc(f)}\n\n"
    lean+=f"def positiveCertificateConstant : ℤ := {scale}\n\n"
    lean+="end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.Accelerator\n"
    a.lean_data.write_text(lean)
print("Native carrier and seven literal integer cells read; two primitive rows of bidegree (5,6).")
print("Two original projections of degree 54 have gcd g^12; degree and gcd reproduced at four primes.")
print("A D + B (XNN/2) + C ((XXN+XNX)/4) = nonzero integer times g^4.")
print("total degree",degree,"signed L1 bits",bound.bit_length(),"stride",stride,"witness",sha256(body.encode()).hexdigest())
