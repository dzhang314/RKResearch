#!/usr/bin/env python3
"""Exact base-point cubic and all formal data needed for squared projection factors."""
from hashlib import sha256
from json import dumps,loads
from os import environ,pathsep
from pathlib import Path
from sys import argv
from flint import fmpq
assert argv[1:] in ([],['direct'])
direct0=bool(argv[1:]); here=Path(__file__).resolve().parent
roots=tuple(Path(r).resolve() for r in environ.get('RK_M5_INPUT_ROOTS',str(here.parent)).split(pathsep))
pins=dict(line.split('\t') for line in (here/'PINNED.tsv').read_text().splitlines()[1:])
mn,h=next((n,h) for n,h in pins.items() if n.endswith('-fourth-copy-interposed-exterior-mean'))
loc=next(r/mn for r in roots if (r/mn/'SHA256SUMS').is_file() and
         sha256((r/mn/'SHA256SUMS').read_bytes()).hexdigest()==h)
vec=loads((loc/'coeffs.json').read_text())
def load(s):
    n,h=next((n,h) for n,h in pins.items() if n.endswith(s))
    return next(r/n/'formal.py' for r in roots if (r/n/'SHA256SUMS').is_file() and
                sha256((r/n/'SHA256SUMS').read_bytes()).hexdigest()==h)
d=load('-fourth-copy-no-prior-clock-locus').read_text()
assert d.count('\nP=Rat(1);')==1 and d.count('("a","b","x","u")')==1
exec(d.split('\nP=Rat(1);')[0].replace('("a","b","x","u")','("b","c","u","v","z")').replace('ar,br,xr,ur=C.gens()','ar,br,xr,ur,vr=C.gens()'))
assert direct==direct0
B,Cc,U0,V0,Z=C.gens()
b,c,z=map(Rat,(B,Cc,Z)); a=Rat(1); ts=(a,b,c)
one=Rat(1);e=one/6
def ev(s,U,V,Z):
    return sum(Rat(C.constant(fmpq(n,d)))*b**i*c**j*U**k*V**l*Z**m for (i,j,k,l,m),n,d in vec[s])
def pilot(t):
    u,v=tuple(x for x in ts if x!=t)
    return (-3*z*z+5*(u+v)*z-10*u*v)/(t*(t-u)*(t-v))
m=tuple(pilot(t) for t in ts)
U=-e*(c-a)*m[0]/((c-b)*m[1]); V=e*(b-a)*m[0]/((c-b)*m[2])
assert sum(t*d for t,d in zip(m,(e,U,V)))==0
assert sum(t*w*d for t,w,d in zip(m,ts,(e,U,V)))==0
d= Cc*Z-2*Cc-3*Z**2/5+Z
n=-B**2*Cc/3+B**2*Z/6+B*Cc*Z/6-B*Z**2/10
assert U==Rat(n,d)
chi=2*Z**3-3*(1+B+Cc)*Z**2+5*(B+Cc+B*Cc)*Z-10*B*Cc
for s in ('F','R'):
    r=ev(s,U,V,z)
    assert (r.n%chi).is_zero()
assert ev('F',b*b/6,c*c/6,Rat(0))==0 and ev('R',b*b/6,c*c/6,Rat(0))==0
lin=U0*d-n
if not direct: A=chi.resultant(lin,4)
else:
    def co(f,i):
        return C.from_dict({(a,b,c,d,0):v for (a,b,c,d,e),v in f.to_dict().items() if i==e})
    q,k=(tuple(co(t,j) for j in range(n,-1,-1)) for t,n in ((chi,3),(lin,2)))
    zero=C.constant(0)
    S=[q+(zero,),(zero,)+q,k+(zero,zero),(zero,)+k+(zero,),(zero,zero)+k]
    A=sum((-1)**sum(p[i]>p[j] for i,j in combinations(range(5),2)) *
          prod(S[i][p[i]] for i in range(5)) for p in permutations(range(5)))
S,Rr=divmod(A,Cc**2)
assert Rr.is_zero() and S.degrees()==(7,2,3,0,0)
data=dumps([[list(map(int,ix)),int(v.numerator),int(v.denominator)] for ix,v in sorted(S.to_dict().items())],
          separators=(',',':'))+'\n'
p=here/'base-cubic.json'
assert p.read_text()==data
print("Exact singular-mean cubic and both F/R base-point identities independently verified.")

