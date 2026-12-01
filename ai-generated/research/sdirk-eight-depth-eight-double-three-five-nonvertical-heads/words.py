from importlib.machinery import SourceFileLoader
from pathlib import Path
from itertools import product
from functools import lru_cache
from math import factorial
from flint import fmpz_mpoly_ctx as MC,fmpz_poly as Z
R=Path(__file__).resolve().parent.parent;m=SourceFileLoader('shortLong',str(R/'sdirk-eight-depth-eight-double-three-five-finite-diagonals/cuts.py')).load_module()
def raw(k,g,u,v,middle=None):
 S=[j for j in range(3,8) if j!=k];one=(0*g+1);zero=0*g
 @lru_cache(None)
 def word(w):return sum(((40320//factorial(i+1))*x for i,x in enumerate(m.q.spin(m.q.head(g,u),w,g))),zero)
 c=one-g*(1+2*v);d=one-g*(1+v)
 def read(z):
  y=zero
  for bits in product((0,1),repeat=len(z)):
   t=list('NNNNN');s=one
   for (j,(x,h)),bit in zip(z,bits):
    assert t[j]=='N'
    if bit:t[j]='I';s*=-x
    else:t[j]='C';s*=h
   y+=s*word(''.join(t))
  return y
 def cov(l,r,V):
  ll=[(S[i]-3,V[i]) for i in l];rr=[(S[j]-4,V[j]) for j in r];return read(())*read(ll+rr)-read(ll)*read(rr)
 coords=[(zero,one),(zero,one),(c,one),(d,one)]
 if middle is not None:
  coords[:2]=middle;return [cov(i,j,coords) for i,j in [([0],[2]),([0],[3]),([1],[3]),([0],[2,3]),([0,1],[3])]]
 def coeff(i,js):
  coords[i]=(zero,one);C=cov([i],js,coords);coords[i]=(one,zero);B=cov([i],js,coords);return (C,B)
 ac=coeff(0,[2]);ad=coeff(0,[3]);bd=coeff(1,[3]);acd=coeff(0,[2,3]);J=ac[0]*ad[1]-ac[1]*ad[0]
 c1=(-ac[0],ac[1]);c2=(-bd[0],bd[1]);coords[0]=c1;coords[1]=c2
 U=cov([0],[2,3],coords);B=cov([0,1],[3],coords)
 # If its first raw map is (0,0), also map via d and via the degree-2 trilinear.
 UU=ad[0]*acd[1]-ad[1]*acd[0];coords[0]=(-ad[0],ad[1]);BB=cov([0,1],[3],coords)
 return [J,U,B,UU,BB]
def actual(g,u,v):
 w=lambda q:m.q.central(q,g,u,v);D=w('NIN');a=w('NCN');b=w('NNC')
 return raw(3,g,u,v,[(a,D),(b,D)])+raw(5,g,v,u,[(D-b,D),(D-a,D)])
