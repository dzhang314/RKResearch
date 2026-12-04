"""Ten small opening residues; independent interpolation and base arithmetic."""
from contextlib import redirect_stdout
from functools import reduce
from fractions import Fraction
from hashlib import sha256
import io
import os
from pathlib import Path
import runpy
from flint import nmod_poly

here=Path(__file__).resolve().parent
with redirect_stdout(io.StringIO()):
    saved=runpy.run_path(os.environ["P34_SATURATE"])
section=saved["sec"]
assert sha256(section.read_bytes()).hexdigest()=="bd1272c86912da75c011302c9b8cae20e7b051a6312cb6364a6a46fd7417d61c"
body=section.read_text().split("# Independent fixed (2,6)",1)[0]
INT=(
    (720,0,0,0,0,0,0),
    (-1764,4320,-5400,4800,-2700,864,-120),
    (1624,-6264,10530,-10160,5940,-1944,274),
    (-735,3480,-6915,7440,-4605,1560,-225),
    (175,-930,2055,-2420,1605,-570,85),
    (-21,120,-285,360,-255,96,-15),
    (1,-6,15,-20,15,-6,1),
)
assert all(sum(INT[i][j]*j**k for j in range(7))==720*(i==k)for i in range(7) for k in range(7))
q=337
assert 22*720==47*q+1
def poly(x): return nmod_poly(x,q)
def ints(x): return [int(v)for v in x]
def plus(x,y):
    return [( (x[i] if i<len(x) else 0)+(y[i] if i<len(y) else 0))%q for i in range(max(len(x),len(y)))]
def scale(x,v): return [a*v%q for a in x]
def mul(x,y):
    if not x or not y:return []
    t=[0]*(len(x)+len(y)-1)
    for i,a in enumerate(x):
        for j,b in enumerate(y):t[i+j]=(t[i+j]+a*b)%q
    return t
def mod(x,H):
    y=[a%q for a in x]
    d=len(H)-1; assert H[-1]==1
    for k in range(len(y)-1,d-1,-1):
        a=y[k]
        for j,c in enumerate(H):y[k-d+j]=(y[k-d+j]-a*c)%q
    while y and y[-1]==0:y.pop()
    return y
def costcheck(z,v,H,expected):
    a,b,c=v
    f=list(reversed(z))
    d=len(f)-1
    r,s=[],[]
    powers=[None]*(d+1);powers[0]=[1]
    for i in range(d):powers[i+1]=mod(mul(powers[i],c),H)
    # Plain integer modular convolution with truncation; no FLINT norm code.
    for i,entry in enumerate(f):
        r,s=(mod(plus(scale(mul(mul(a,c),s),-1),mul(entry,powers[i])),H),
             mod(plus(r,scale(mul(b,s),-1)),H))
    det=mod(plus(plus(mul(r,r),scale(mul(mul(b,r),s),-1)),mul(mul(a,c),mul(s,s))),H)
    assert det==expected
    return det
pilot=None
for row in saved["good"]:
    z=row["root"];p=poly(row["sat"]);m=p.degree()
    monic=p*pow(int(p.leading_coefficient()),-1,q)
    h=ints(monic)
    source=body.replace("prime=1009","prime=337").replace("g=poly([3]);","g=poly(["+str(z)+"]);")
    env={}
    exec(compile(source,str(section),"exec"),env)
    parts=[ints(env[name]%monic)for name in ("a","b","c")]
    coeffs=[ints(c%monic)for c in env["K"]]
    samples=[reduce(plus,(scale(c,j**i)for i,c in enumerate(coeffs)),[])for j in range(7)]
    samples=[mod(s,h)for s in samples]
    recon=[mod(scale(reduce(plus,(scale(samples[j],INT[i][j])for j in range(7)),[]),22),h)for i in range(7)]
    assert recon==coeffs
    norm=costcheck(recon,parts,h,row["nmod"])
    assert mod(mul(row["B"],norm),h)==[1]
    print(z,"degree",m,"remainder",norm,"inverse",row["B"])
    if z==281:
        pilot=(h,parts,samples,norm,row["B"])
assert pilot is not None
print("small pilot, 281:",pilot)
