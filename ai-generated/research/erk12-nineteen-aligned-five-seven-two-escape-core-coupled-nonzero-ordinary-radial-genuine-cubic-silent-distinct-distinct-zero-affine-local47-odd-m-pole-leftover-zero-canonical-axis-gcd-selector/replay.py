from functools import reduce
from hashlib import sha256
from math import gcd
from pathlib import Path
from flint import fmpz_mod_poly_ctx

base = Path(__file__).resolve().parent.parent
source, model = base/'erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-odd-m-pole-leftover-zero-guarded-axis-projection', base/'erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-generic-finite-scales'
def verifies(path,digest):
    assert sha256(path.read_bytes()).hexdigest() == digest, path
verifies(source/'SHA256SUMS','114223103d51faedc8875300bbbbfeea76bc904b9f473dc6b7f51e34da0ff264')
verifies(model/'SHA256SUMS','7452359a978a0ffa796766fa828603f42c67e7065e08f25fd7b9268b2109e5d9')
verifies(model/'replay.py','60832ed403fee3b42f985bf6d50b88ed2a128916cf5ec74596a08aeb426ea9c3')

p = 47
U = fmpz_mod_poly_ctx(p)
t = U.gen()
A = 132*(2*t)**5-330*(2*t)**4+300*(2*t)**3-120*(2*t)**2+40*t-1
Qt = 528*t**4-528*t**3+180*t**2-24*t+1
L = -40*t*Qt
W = 20*t*t*Qt.derivative()-L
assert W == 4*t**5+28*t**4+18*t**3+17*t**2+40*t
P = 27*t**4+29*t**3+6*t**2-2*t+27
assert int(P(33))==40 and int(P(38))==27
guard = t*A*L
support = W*P
removed = []
while support.degree()>0:
    g = support.gcd(guard)
    if g.degree()==0:
        break
    q,rem=divmod(support,g)
    assert rem.degree()<0 and q*g==support
    removed.append(g.degree())
    support=q
print('axis support degree',support.degree(),'guard removal degrees',tuple(removed),flush=True)
assert support.degree()<=9
if support.degree()==0:
    print('no eligible scale support after exact unit guards',flush=True)
    raise SystemExit(0)

src=(model/'replay.py').read_text()
fence='\nfac=G.factor()'
assert src.count(fence)==1
head=src.split(fence,1)[0]
assert head.rstrip().endswith('G=sqs[0].n.gcd(sqs[1].n)')
values={'__file__':str(model/'replay.py')}
exec(compile(head,str(model/'replay.py'),'exec'),values)
G,x=values['G'],values['t0']
assert tuple(G.degrees())==(127,36)
F=G//x
assert x*F==G and tuple(F.degrees())==(126,36)
raw=F.to_dict()
cont=reduce(gcd,(int(c) for c in raw.values()),0)
assert cont>0 and len(raw)<=127*37
axis = U([int(raw.get((i,0),0))//cont%p for i in range(127)])
g = support.gcd(axis)
def co(f):
    return tuple(int(z) for z in f.coeffs())
print('canonical F(t,0) degree',axis.degree(),'guard-paid axis gcd',co(g),flush=True)
parts=[] if g.degree()==0 else g.factor()[1]
assert g.degree()==sum(f.degree()*e for f,e in parts)
print('necessary odd nonrational axis support',
      tuple(sorted((f.degree(),e,co(f)) for f,e in parts if f.degree()>1 and f.degree()%2==1)),flush=True)
