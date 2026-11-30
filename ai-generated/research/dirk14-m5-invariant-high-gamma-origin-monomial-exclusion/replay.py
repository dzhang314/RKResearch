from sparse_int import P,var,sylvester
from itertools import combinations
from sys import argv
from pathlib import Path
from math import isqrt
try:
 from flint import fmpz_mpoly_ctx,nmod_poly
except ImportError:
 fmpz_mpoly_ctx=nmod_poly=None
D=[1,-27,225,-825,1485,-1287,429]
PRIMES=(1237,1361,202751,202987)
s,t,_,_=map(var,range(4))
Z=P(0);one=P(1)
d=(s-7)*(s-6)*(s-5)
qb=[P(24),36*(s-5),12*(s-6)*(s-5),d]
E=-s*(s-7)*(s-2)*(s-1)
F=[P(6),6*(s-4),(s-4)*(s-5)]
D0=[k*t**j for j,k in enumerate(D)]
def rembar(f,g):
 f=f[:]
 steps=max(0,len(f)-len(g)+1)
 for j in range(steps-1,-1,-1):
  u=f[j+len(g)-1]
  f=[v*g[-1] for v in f]
  for i,b in enumerate(g):f[j+i]-=u*b
 assert not any(f[len(g)-1:])
 return f[:len(g)-1],steps
def reduce(g):
 ex=[]
 for k in range(8):
  v=0
  while True:
   q,r=g.linear_div(0,k)
   if r:break
   assert q
   g=q;v+=1
  ex.append(v)
 return g,tuple(ex)
R,n=rembar(D0,qb)
P5=sum(D0)

INPUTS=[
 ((11,(0,0,0,0,0,2,2,1)),(10,(0,0,0,0,0,3,2,1)),(10,(0,0,0,0,0,3,2,1))),
 ((11,(0,0,0,0,0,3,3,2)),(10,(0,0,0,0,0,4,3,2)),(10,(0,0,0,0,0,4,3,2))),
 ((11,(0,0,0,0,0,4,4,3)),(10,(0,0,0,0,0,5,4,3)),(10,(0,0,0,0,0,5,4,3))),
]
RESULTS=[
 ((108,(6,6,6,0,1,6,10,24),49),(114,(6,6,6,0,1,10,10,24),51),(108,(6,6,6,0,1,5,10,24),50)),
 ((102,(6,6,6,1,0,6,6,24),47),(108,(6,6,6,1,0,6,6,24),53),(102,(6,6,6,1,0,4,6,24),49)),
 ((96,(6,6,6,0,0,4,5,24),45),(102,(6,6,6,0,0,5,5,24),50),(96,(6,6,6,0,0,4,5,24),45)),
]
def derive():
    ck=fmpz_mpoly_ctx.get(('s','t','a','b')) if fmpz_mpoly_ctx is not None else None
    cases=[]
    for h in range(3):
        V,m=rembar([Z]*h+F,qb)
        G=[reduce(E*rr*d**m-12*d**n*P5*vv) for rr,vv in zip(R,V)]
        assert tuple((g.deg(0),v) for g,v in G)==INPUTS[h]
        assert all(g.deg(1)==6 for g,_ in G)
        rs=[]
        for k,(i,j) in enumerate(combinations(range(3),2)):
            gi,gj=G[i][0],G[j][0]
            V=sylvester(gi,gj)
            if ck is not None:
                assert ck.from_dict(gi.d).resultant(ck.from_dict(gj.d),1).to_dict()==V.d
            w,ex=reduce(V)
            assert (V.deg(0),ex,w.deg(0))==RESULTS[h][k]
            rs.append(w)
        cases.append(rs)
    return cases

def trim(f):
    while f and f[-1]==0:f.pop()
    return f
def rem(f,g,p):
    f=f[:]
    inv=pow(g[-1],-1,p)
    for j in range(len(f)-len(g),-1,-1):
        c=f[j+len(g)-1]*inv%p
        for k,b in enumerate(g):f[j+k]=(f[j+k]-c*b)%p
    return trim(f[:len(g)-1])
def gcd(f,g,p):
    while g:f,g=g,rem(f,g,p)
    assert f
    return [x*pow(f[-1],-1,p)%p for x in f]
def finite(cases,p):
    assert p>7 and 429%p and all(p%j for j in range(2,isqrt(p)+1))
    rs=[]
    for h,vs in enumerate(cases):
        v=[f.specialize(0,0,p) for f in vs]
        assert all(f[-1] for f in v)
        assert gcd(gcd(v[0],v[1],p),v[2],p)==[1]
        if nmod_poly is not None:
            a,b,c=map(lambda f:nmod_poly(f,p),v)
            g=a.gcd(b).gcd(c)
            assert g.degree()==0 and not g.is_zero()
        rs.append(v)
    return rs

if __name__=='__main__':
    out=derive()
    for p in PRIMES:
        v=finite(out,p)
        if p==1237:
            line='def data1237 : List (List (List Int)) := '+repr(v)
            if '--emit-lean' in argv:print(line)
            else:
                path=Path(__file__).with_name('M5InvariantOriginMonomial.lean')
                assert line in path.read_text().splitlines()
        if '--emit-lean' not in argv:
            print(p,"9 guarded degrees and 3 constant gcds; leading residues",
                  [[f[-1] for f in q] for q in v])
    if '--emit-lean' not in argv:
        print("Exact removed powers and integer determinant replay"
              +(" agree with FLINT." if nmod_poly is not None else " verified."))
