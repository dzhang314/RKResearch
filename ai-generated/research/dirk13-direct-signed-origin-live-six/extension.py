#!/usr/bin/env python3
"""Seven genuine ghost rows, guarded by exact rational interval arithmetic.

The interval computations certify only signs and nonzero divisions.
The causal equalities follow from the exact algebraic formulas below.
"""
from fractions import Fraction as F
from math import isqrt
from sympy.polys.rings import ring
from replay import (K,rat,zero,one,sqrt31,u,v,t,dirty,beta,H,ht,cardinal,shape4,
                    shape5,shape6,shapeAh,shapeAch,weights,A)

R,x = ring("z",K)
def ground(a): return R.ground_new(a)
def interp(ns,vs):
    return sum((R.from_dict({(j,): a*v for j,a in enumerate(cardinal(ns,i))})
                for i,v in enumerate(vs)),R.zero)
def factors(ns):
    p=R.one
    for a in ns:p*=x-a
    return p

gs=[u,v,t]
ss=[u,v,one,t]
hh=[H[0],H[1],ht]
e4=shape4[0]
e5=interp(gs[:2],shape5[:2]); e6=interp(gs,shape6)
Ra=interp(gs[:2],shapeAh[:2]); Sa=interp(gs,shapeAch)
M0=[None]+[ground(-beta*dirty**i) for i in range(1,6)]
M1=[None]+[x**(i+1)/rat(i+1) for i in range(1,6)]
M0[3]+=e4; M0[4]+=e5; M0[5]+=e6
mom=[M0,M1]
Xs=factors(ss)
O=[R.zero,R.zero]
B=[-x*Xs*Ra,R.zero]
for j in (0,1,3): # static ghost, not the anchor
    vj=ss[j]
    hj=hh[(0,1,3).index(j)]
    L=cardinal(ss,j)
    for k in range(2):
        G=sum((ground(a/vj)*(mom[k][m+2]-x*mom[k][m+1])
               for m,a in enumerate(L)),R.zero)
        O[k]+=hj*G
        B[k]-=x*hj*G*factors([z for z in ss if z != vj])
O[0]-=Sa-x*Ra
D=[sum((ground(a)*mk[m+1] for (m,),a in Xs.items()),R.zero) for mk in mom]
p,q=O[1],O[0]
raw=B[1]*q*q-(B[0]+D[1])*q*p+D[0]*p*p
known=x**4*factors(gs)**2
quartic=raw.exquo(known)
assert [p.degree(),q.degree(),raw.degree(),quartic.degree()]==[6,2,14,4]
assert all(quartic.gcd(j).degree()==0 for j in (p,q))
assert p.gcd(q).degree()==0
quadratic=x*x+(rat(-2529,1640)+rat(179,1640)*sqrt31)*x+rat(389,820)-rat(203,1640)*sqrt31
assert quartic==quartic.LC*quadratic**2

class I:
    def __init__(self,lo,hi=None):
        if isinstance(lo,I):self.lo,self.hi=lo.lo,lo.hi
        else:
            lo,hi=F(lo),F(lo if hi is None else hi)
            S=10**70
            self.lo=F((lo.numerator*S)//lo.denominator,S)
            self.hi=F(-((-hi.numerator*S)//hi.denominator),S)
        assert self.lo<=self.hi
    def __add__(self,z):
        z=I(z);return I(self.lo+z.lo,self.hi+z.hi)
    __radd__=__add__
    def __neg__(self):return I(-self.hi,-self.lo)
    def __sub__(self,z):return self+-I(z)
    def __rsub__(self,z):return I(z)+-self
    def __mul__(self,z):
        z=I(z);v=[a*b for a in (self.lo,self.hi) for b in (z.lo,z.hi)]
        return I(min(v),max(v))
    __rmul__=__mul__
    def sign(self):
        return 1 if self.lo>0 else -1 if self.hi<0 else 0
    def __truediv__(self,z):
        z=I(z);assert z.sign()
        return self*I(1/z.hi,1/z.lo)
    def __rtruediv__(self,z):return I(z)/self
    def __pow__(self,k):
        assert k>=0
        w=I(1)
        for _ in range(k):w*=self
        return w
    def sqrt(self):
        assert self.lo>=0
        S=10**75
        fn=lambda g:isqrt((g.numerator*S*S)//g.denominator)
        return I(F(fn(self.lo),S),F(1+fn(self.hi),S))
    def inside(self,a,b):return F(a)<self.lo<=self.hi<F(b)

alpha=I(6).sqrt()+I(31).sqrt()
assert str(K.ext)=="sqrt(6) + sqrt(31)"
def ib(a):
    ans=I(0)
    for c in a.rep:
        ans=ans*alpha+F(c.numerator,c.denominator)
    return ans
def ieval(g,z):
    ans=I(0)
    for j in range(g.degree(),-1,-1):
        ans=ans*z+ib(g.get((j,),zero))
    return ans
z4=I(F(11252537559878,10**13),
     F(11252537559879,10**13))
assert ieval(quadratic,I(z4.lo)).sign()*ieval(quadratic,I(z4.hi)).sign()==-1
assert ieval(quadratic.diff(x),z4).sign()!=0
assert ieval(p,z4).sign() and ieval(q,z4).sign()
h4=-ieval(p,z4)/ieval(q,z4)
assert h4.inside(F(-59,100),F(-58,100))

def ipoly_mul(p,q):
    out=[I(0) for _ in range(len(p)+len(q)-1)]
    for i,a in enumerate(p):
        for j,b in enumerate(q):out[i+j]+=a*b
    return out
def icard(ns,i):
    out=[I(1)]
    for j,b in enumerate(ns):
        if j!=i:out=ipoly_mul(out,[-b/(ns[i]-b),1/(ns[i]-b)])
    return out
def imom(ns,mo,start=1):
    out=[sum((u*v for u,v in zip(icard(ns,i),mo))) for i in range(len(ns))]
    return [a/ns[i] for i,a in enumerate(out)] if start else out
def icoeff(ns,vals):
    out=[I(0) for _ in ns]
    for i,b in enumerate(vals):
        for j,a in enumerate(icard(ns,i)):out[j]+=a*b
    return out
def ev(arr,z):
    v=I(0)
    for a in reversed(arr):v=v*z+a
    return v

ui,vi,ti,di,bi=map(ib,(u,v,t,dirty,beta))
ghost=[ui,vi,ti,z4]
amp=[ib(j) for j in hh]+[h4]
static=[ui,vi,I(1),ti,z4]
Sstatic=[amp[0],amp[1],I(0),amp[2],amp[3]]
def ir0(z):return [ieval(M0[j],z) for j in range(1,6)]
def ir1(z):return [z**(i+1)/(i+1) for i in range(1,6)]
def idot(a,b):return sum(x*y for x,y in zip(a,b))

# Fourth row: polynomial identity selects k=1/h4; all five taps are recovered.
a4=imom(static,[a+b/h4 for a,b in zip(ir0(z4),ir1(z4))])

z5=I(F(5,4))
a0=imom(static,ir0(z5)); a1=imom(static,ir1(z5))
null=imom(static,[-z5**i for i in range(1,6)])
diff=[h*(z-z5) for h,z in zip(Sstatic,static)]
el= idot(diff,null)
assert el.inside(-3,-1)
ra=ieval(Ra,z5); sa=ieval(Sa,z5)
l0=(sa-z5*ra-idot(diff,a0))/el
l1=-idot(diff,a1)/el
f2=idot(Sstatic,[a+l1*n for a,n in zip(a1,null)])
f1=idot(Sstatic,[a+l0*n for a,n in zip(a0,null)])+l1-ra
f0=l0
disc=f1*f1-4*f2*f0
assert f2.inside(-1,F(-7,10)) and disc.inside(2,3)
k5=(-f1+disc.sqrt())/(2*f2)
assert k5.inside(F(-21,10),-2)
h5=1/k5
a5=[a+b*k5+(l0+l1*k5)*n for a,b,n in zip(a0,a1,null)]+[l0+l1*k5]

ghost.append(z5);amp.append(h5)
Hp=icoeff(ghost,amp)
assert Hp[0].inside(5,F(11,2)) and ev(Hp,I(1)).inside(-1,F(-9,10))

def last_ghost(z, extra=False):
    hz=ev(Hp,z); assert hz.sign()
    mo=[a+b/hz for a,b in zip(ir0(z),ir1(z))]
    # The anchor is the only non-ghost node in the moment equations here.
    ac=(idot(Hp,mo)-ieval(Sa,z))/ev(Hp,I(1))
    gm=[a-ac for a in mo]
    gm0=(ieval(Ra,z)-idot(Hp[1:],gm))/Hp[0]
    if extra:
        ns=ghost[:]           # first six ghosts, own diagonal zero
    else:
        ns=ghost+[z]         # first five ghosts and own diagonal
    assert len(ns)==6
    a=imom(ns,[gm0]+gm,start=0)
    return hz,a,ac

z6,z7=I(F(-3,4)),I(F(7,4))
h6,aa6,ac6=last_ghost(z6)
ghost.append(z6);amp.append(h6)
h7,aa7,ac7=last_ghost(z7,extra=True)
ghost.append(z7);amp.append(h7)

# Restore all lower-triangular rows in physical chronology. Enclosures
# are a supplementary diagnostic, not the proof of the imposed equalities.
chron=[I(0),di,ui,vi,I(1),ti,z4,z5,z6,z7]
ai=[[ib(v) for v in row] for row in A]
def addrow(t,h,normalized):
    row=[I(0),bi*h]+[h*a for a in normalized]
    row[0]=t-sum(row)
    ai.append(row)
addrow(z4,h4,a4)
addrow(z5,h5,a5)
addrow(z6,h6,[*aa6[:2],ac6,*aa6[2:]])
addrow(z7,h7,[*aa7[:2],ac7,*aa7[2:],I(0)])
assert [len(row) for row in ai]==list(range(1,11))
for i,row in enumerate(ai):
    assert all(a.inside(-150,150) for a in row)

# Check separations for the actual physical scale a, from the nine
# weighted-root boxes in replay.py. The anchor is their one intended hit.
from replay import intervals
a=I(F(42,100),F(43,100))
assert all((t*a).hi<u0 or v0<(t*a).lo
           for t in chron[1:4]+chron[5:] for u0,v0 in intervals)
assert all((t*a).hi<1 for t in chron[1:4]+chron[5:])
assert all((p-q).sign() for i,p in enumerate(chron) for q in chron[:i])

print("Fourth ghost: exact quadratic-square eliminant, unique real sign bracket, two inverse-amplitude guards.")
print("Fifth ghost: exact quadratic with discriminant in (2,3), inverse amplitude in (-2.1,-2).")
print("Quartic H: H(0) in (5,5.5), H(1) in (-1,-0.9); last two ghost solves guarded.")
print("All ten chronological rows and all seven ghosts are distinct; low flag assembled.")

# Independent interval evaluation of every paid low birth and action.
# This is a cross-check of execution only, not an inference of equality.
def near_zero(r,eps=F(1,1000)):
    assert r.lo<=0<=r.hi and r.inside(-eps,eps)
Hphys=[I(0),I(0),*amp[:2],I(0),*amp[2:]]
for i,(row,t0) in enumerate(zip(ai,chron)):
    near_zero(sum(row)-t0)
    near_zero(idot(row,chron)-t0**2/2)
    if i!=1:
        near_zero(idot(row,[x**2 for x in chron])-t0**3/3)
    if i in (2,3,5,6,7,8,9):
        h0=Hphys[i]
        for j,m in ((3,ground(e4)),(4,e5),(5,e6)):
            near_zero((idot(row,[x**j for x in chron])-t0**(j+1)/(j+1))/h0-ieval(m,t0))
        near_zero(row[1]-bi*h0)
        near_zero(idot(row,Hphys)/h0-ieval(Ra,t0))
        near_zero(idot(row,[a*b for a,b in zip(Hphys,chron)])/h0-ieval(Sa,t0))
print("Independent physical-rows enclosure replay: row sums plus all low births and actions.")
