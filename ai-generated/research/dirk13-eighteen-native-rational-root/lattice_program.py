"""Exact rational arithmetic circuit for the actual DIRK13 Jacobi root.

The first five variables are k, v, h, w, s. In place of square-root operations
there are three explicit quadratic residuals; a certified small box later
selects the intended branch. The last three variables have identity residuals.
"""
from pathlib import Path
from fractions import Fraction
from functools import lru_cache
from math import prod
import sys
import mpmath as mp
import sympy as sp

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent / "dirk13-eighteen-repeated-pair-real"))
import data as a

consts, ops2 = [], []
@lru_cache(None)
def ix(op, l, r):
    i = len(ops2)
    ops2.append((op,l,r))
    return i

class W:
    __slots__ = ('i', 'v')
    def __init__(self,i,v=None):
        self.i, self.v = i,v
    def __add__(self, q):
        q=literal(q)
        if self.v==0: return q
        if q.v==0: return self
        if self.v is not None and q.v is not None: return literal(self.v+q.v)
        return W(ix(2,self.i,q.i))
    __radd__=__add__
    def __neg__(self):
        return literal(-self.v) if self.v is not None else W(ix(3,self.i,0))
    def __sub__(self,q): return self+(-literal(q))
    def __rsub__(self,q): return literal(q)+(-self)
    def __mul__(self, q):
        q=literal(q)
        if self.v==0 or q.v==0: return literal(0)
        if self.v==1: return q
        if q.v==1: return self
        if self.v is not None and q.v is not None: return literal(self.v*q.v)
        return W(ix(4,self.i,q.i))
    __rmul__=__mul__
    def inv(self):
        if self.v is not None: return literal(1/self.v)
        return W(ix(5,self.i,0))
    def __truediv__(self,q): return self*literal(q).inv()
    def __rtruediv__(self,q): return literal(q)*self.inv()
    def __pow__(self,n):
        assert n>=0
        return prod([self]*n,start=literal(1))

@lru_cache(None)
def cq(q):
    n,d = q.numerator,q.denominator
    c = len(consts)
    consts.append((n,d))
    return W(ix(0,c,0),q)

def literal(q):
    if isinstance(q,W): return q
    return cq(Fraction(str(q)))

def ev(p,x):
    o = literal(0)
    for c in reversed(p): o = o*x+literal(c)
    return o

def fieldcoeff(v,k):
    o = literal(0)
    for c in v.to_list(): o = o*k+literal(str(c))
    return o

def fieldpoly(poly,k):
    return [fieldcoeff(v,k) for v in reversed(poly.rep.to_list())]

def add(p,q):
    return [(p[i] if i<len(p) else 0)+(q[i] if i<len(q) else 0) for i in range(max(len(p),len(q)))]

def scale(p,q): return [literal(c)*q for c in p]
def X(p): return [literal(0),*p]
def J(p): return [literal(0),*[literal(c)/(i+1) for i,c in enumerate(p)]]
def at(p,i): return p[i] if i<len(p) else literal(0)

k,v,h,w,s,*dummy = [W(ix(1,i,0)) for i in range(8)]
K = [literal(a.F.nth(i)) for i in range(3)]
q5 = fieldpoly(a.q5,k)
p,m,B,Q,C,R,aa,ii = [fieldpoly(q,k) for q in (a.P,a.M,a.B,a.VQ,a.C,a.R,a.A,a.I)]
av,iv = ev(aa,v),ev(ii,v)
hv = -iv/av
mv = ev(m,v)
eta = (hv-ev(p,v))/mv
P1 = add(p,scale(m,eta))
P2 = add(X(p),scale(m,eta*v))
M6 = add(X(m),scale(m,-v))
T = lambda t: add(add([literal(a.la)*at(t,3)],scale(B,at(t,4))),scale(C,at(t,5)))
JP1=J(P1)
D0=add(J(P2),scale(X(JP1),-1))
H0=add(add(T(P1),[literal(-a.Kap)]),scale(Q,-1))
H1=add(add(T(P2),scale(X(T(P1)),-1)),add([literal(-a.Kap),literal(a.Kap)],add(X(Q),scale(R,-1))))
co,dp,pp,jp,ll,mm = [ev(t,w) for t in (H1,D0,P1,JP1,H0,M6)]
bb=dp-pp*co-mm*ll*eta
cc=-pp*dp-mm*jp*eta
y=[literal(1),literal(a.r),literal(a.u),literal(a.z),v,w]
g=[literal(a.hd/2),literal(a.hr),literal(a.hu),k,hv,h]
weightDen=[gi*prod((yi-zj for j,zj in enumerate(y) if j!=i),start=literal(1)) for i,(yi,gi) in enumerate(zip(y,g))]
weight=[yi/dd for yi,dd in zip(y,weightDen)]
jacobi=[]
jacobiTerms=[]
jacobiCoeff=[]
for n in (5,6):
    pol=sp.Poly(sp.jacobi(n,1,1,2*a.X-1),a.X)
    cf=[literal(pol.nth(i)) for i in range(n+1)]
    jacobiCoeff.append([pol.nth(i) for i in range(n+1)])
    terms=[wi*ev(cf,s*yi) for wi,yi in zip(weight,y)]
    jacobiTerms.append(terms)
    jacobi.append(sum(terms,literal(0)))

f0=(ev(K,k)/K[2]); f1=ev(q5,v); f2=(co*h+bb)*h+cc
out=[z.i for z in (f0,f1,f2,*jacobi,*dummy)]
# Named intermediate registers are good test points for physical binding.
named = {n:q.i for n,q in {
    'headLead': co,'headLinear':bb,'headConst':cc,'fifthAmp':hv,
    'fifthSlope':eta,'fifthHeadGuard':av,'fifthHull':mv,'secondHull':mm,
    'secondShift':pp,'jacobi5':jacobi[0],'jacobi6':jacobi[1],
    **{f'lagrangeWeight{i}':wi for i,wi in enumerate(weight)},
}.items()}

def numeric(x, derivative=False):
    vals,jets=[],[]
    for op,i,j in ops2:
        if op==0:
            n,d=consts[i]; val=mp.mpf(n)/d
        elif op==1: val=x[i]
        elif op==2: val=vals[i]+vals[j]
        elif op==3: val=-vals[i]
        elif op==4: val=vals[i]*vals[j]
        elif op==5: val=1/vals[i]
        else: raise ValueError(op)
        vals.append(val)
        if not derivative: continue
        if op==0: jet=[mp.mpf(0)]*8
        elif op==1: jet=[mp.mpf(i==t) for t in range(8)]
        elif op==2: jet=[a+b for a,b in zip(jets[i],jets[j])]
        elif op==3: jet=[-a for a in jets[i]]
        elif op==4: jet=[a*vals[j]+vals[i]*b for a,b in zip(jets[i],jets[j])]
        elif op==5: jet=[-a*val**2 for a in jets[i]]
        jets.append(jet)
    return vals,jets

mp.mp.dps=130
def qq(x): return mp.mpf(str(x))
f2n,f1n,f0n = [qq(a.F.nth(j)) for j in (2,1,0)]
kn = (-f1n-mp.sqrt(f1n*f1n-4*f2n*f0n))/(2*f2n)
q5n = [sum(qq(c)*kn**j for j,c in enumerate(reversed(q.to_list())))
       for q in reversed(a.q5.rep.to_list())]
vn=(-q5n[1]-mp.sqrt(q5n[1]**2-4*q5n[0]))/2
wn=qq('-0.0831979832695055024808647360410220985138931946395129134829311320185041610906252753880004881254075153288371339')
sn=qq('-0.0702868146555319492792374421883191729182642003514456066273991374330921556073587736714193447480618683835433324')
# Select the negative-root numerical seed solely to obtain dyadic centers.
# The subsequent exact interval checks prove existence with no numerical premise.
old_x = [kn,vn,mp.mpf(-.25),wn,sn,0,0,0]
vals,_ = numeric(old_x)
ca,cb,cd=[vals[named[p]] for p in ('headLead','headLinear','headConst')]
disc=cb**2-4*ca*cd
assert disc>0 and ca!=0
hn=(-cb-mp.sqrt(disc))/(2*ca)
root0=[kn,vn,hn,wn,sn,0,0,0]
vals,jets=numeric(root0,True)
assert max(abs(vals[i]) for i in out)<mp.mpf('1e-95')
inverse=mp.matrix([jets[i] for i in out])**(-1)
bits=256
dr=lambda v:int(mp.nint(v*(1<<bits)))
data={'bits':bits,'center':[dr(v) for v in root0],
      'inverse':[[dr(inverse[i,j]) for j in range(8)] for i in range(8)]}

def arr(v): return '#['+', '.join(map(str,v))+']'
def it(x): return f'({x})' if x<0 else str(x)

if __name__=='__main__':
    print('registers',len(ops2),'constants',len(consts),'outputs',out)
    print('exact root targets: k,v,h,w,s')
    print([mp.nstr(v,20) for v in root0[:5]])
    print('head discriminant/lead',mp.nstr(disc,20),mp.nstr(ca,20))
    print('rough offset (not used in verification):',mp.nstr(max(abs(vals[i]) for i in out),12))
