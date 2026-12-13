"""Exact six-stage strict SDIRK word-order-six witness, standard library only."""
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product

def zmul(a,b):
    c=[Q(0)]*5
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]+=x*y
    for i in (4,3):
        for j,k in enumerate((48,-72,18)):
            c[i-3+j]+=k*c[i]
    return tuple(c[:3])

def zsum(*rows):
    return tuple(map(sum,zip(*rows)))

@dataclass(frozen=True)
class E:
    c: tuple
    def __init__(self,x=0):
        c=x.c if isinstance(x,E) else tuple(map(Q,x)) if isinstance(x,(tuple,list)) else (Q(x),)+(Q(0),)*5
        assert len(c)==6
        object.__setattr__(self,'c',c)
    def __bool__(self): return any(self.c)
    def __add__(self,y): return E(zsum(self.c,E(y).c))
    __radd__=__add__
    def __neg__(self): return E(tuple(-x for x in self.c))
    def __sub__(self,y): return self+-E(y)
    def __rsub__(self,y): return E(y)+-self
    def __mul__(self,y):
        y=E(y); a,b=self.c[:3],self.c[3:];c,d=y.c[:3],y.c[3:]
        bd=zmul(b,d)
        return E(zsum(zmul(a,c),zmul(bd,(Q(-27),Q(35),Q(-21,8))))+
                 zsum(zmul(a,d),zmul(b,c),zmul(bd,(Q(43),Q(-55),Q(33,8)))))
    __rmul__=__mul__
    def __truediv__(self,y): return self*inverse(E(y))
    def __rtruediv__(self,y): return E(y)*inverse(self)
    def __pow__(self,n):
        assert n>=0
        a=E(1)
        for _ in range(n):a=a*self
        return a

def solve(A,b,one):
    n=len(A)
    L=[list(a)+[x] for a,x in zip(A,b)]
    for i in range(n):
        for k in range(i,n):
            if not L[k][i]: continue
            try: pivot=one/L[k][i]
            except ZeroDivisionError:continue
            break
        else: raise ZeroDivisionError('singular')
        L[i],L[k]=L[k],L[i]
        L[i]=[a*pivot for a in L[i]]
        for j in range(n):
            if i!=j and L[j][i]:
                L[j]=[a-L[j][i]*b for a,b in zip(L[j],L[i])]
    return [row[-1] for row in L]

@lru_cache(None)
def inverse(a):
    if not any(a.c[1:]):return E(1/a.c[0])
    es=[E([int(i==j) for i in range(6)]) for j in range(6)]
    cols=[(a*e).c for e in es]
    b=E(solve(list(zip(*cols)),E(1).c,Q(1)))
    assert a*b==E(1)
    return b

def pmul(a,b):
    c=[E() for _ in range(len(a)+len(b)-1)]
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]+=x*y
    return c

def divlin(P,x):
    q=[E()]*(len(P)-1);c=P[-1]
    for i in range(len(q)-1,-1,-1):
        q[i]=c;c=P[i]+x*c
    return q,c

def mv(A,x):return [sum(a*b for a,b in zip(row,x)) for row in A]
def dot(x,y):return sum(a*b for a,b in zip(x,y))

z=E((0,1,0,0,0,0))
u=E((0,0,0,1,0,0))
Z=lambda x:x**3-18*x*x+72*x-48
H3=lambda x,y:8*y*y-(33*x*x-440*x+344)*y+21*x*x-280*x+216
assert Z(z)==H3(z,u)==E(0)
lo,hi=Q(83,100),Q(84,100)
assert Z(lo)<0<Z(hi)
assert Q(9,2)*hi**2-60*lo+46<0  # H3(z,1/2) upper bound.
assert -Q(21,10)*hi**2+28*lo-Q(522,25)>0  # H3(z,7/10) lower bound.
# By IVT take z in (lo,hi) with Z(z)=0, then u in (1/2,7/10) with H3(z,u)=0.
v=(33*z*z-440*z+344)/8-u
kap=1+2*u-u*u
ell=[-z**3,12*z*z,-30*z,E(20)]
ell_at=lambda x:divlin(ell,x)[1]
alpha=u*kap*ell_at(E(1))
beta=ell_at(1+u)-kap*ell_at(E(1))
d=lambda x:alpha+beta*(x-1)
xi=1-alpha/beta
m=lambda poly:sum(a*z**i/(i+1) for i,a in enumerate(poly))
ell_q,ell_xi=divlin(ell,xi)
def h(F):
    Fq,Fxi=divlin(F,xi)
    return Fxi*m(ell_q)-ell_xi*m(Fq)
P=[E(1)]
for x in (E(1),1+u,1+2*u,z-1-v,z-1):P=pmul(P,[-x,E(1)])
w=h([E(0)]+P)/h(P)
x=[E(1),1+u,1+2*u,w,z-1-v,z-1]
q=[u*kap*ell_at(y)/d(y) for y in x]
r=[(y-1+kap)*e/kap for y,e in zip(x,q)]
b=solve([[y**j for y in x] for j in range(6)],[z**j/(j+1) for j in range(6)],E(1))
B=[[E(int(i==j)) for j in range(6)] for i in range(6)]
for i in range(1,6):
    y=x[i]
    target=[y-1,(y*y+q[i])/2-y,(y**3+y*q[i]+r[i])/3-y*y,r[i]-q[i]]
    if i==5:
        B[5][4]=v*b[4]/b[5]
        target=[v1-B[5][4]*v2 for v1,v2 in zip(target,[E(1),x[4],x[4]**2,q[4]])]
    k=min(i,4)
    axes=[[E(1)]*k,x[:k],[y*y for y in x[:k]],q[:k]][:k]
    B[i][:k]=solve(axes,target[:k],E(1))
assert mv(B,[E(1)]*6)==x
assert [2*a-y*y for a,y in zip(mv(B,x),x)]==q
assert mv(B,q)==r
# A=B/z and C=diag(x)/z. Confirm all unshifted A,C words through degree five.
for s in range(6):
    for word in product('AC',repeat=s):
        f=[E(1)]*6
        scale=s+1
        for j,l in enumerate(word,1):
            if l=='A':f=mv(B,f);scale*=j
            else:f=[a*y for a,y in zip(f,x)]
        assert dot(b,f)==z**s/scale,(s,word)
# This is exactly four times the quadratic-fork order-five residual, in scaled units.
failure=dot(b,[x*x for x in q])
assert inverse(failure)*failure==E(1)
inverse(z)
print('PASS: 63 words (rooted orders 1–6); strict six-stage diagonal 1/z; fails the quadratic order-five condition')

# Compact source-independent guard receipts and a certified bound on the actual residual.
def determinant(A,one):
    A=[list(row) for row in A]
    n=len(A); d=one
    for i in range(n):
        for k in range(i,n):
            if not A[k][i]:continue
            try:ip=one/A[k][i]
            except ZeroDivisionError:continue
            break
        else:raise ZeroDivisionError('singular')
        if i!=k:A[i],A[k]=A[k],A[i];d=-d
        d*=A[i][i]
        for j in range(i+1,n):
            t=A[j][i]*ip
            A[j]=[a-t*b for a,b in zip(A[j],A[i])]
    return d

def nm(x):
    es=[E([int(i==j) for i in range(6)]) for j in range(6)]
    return determinant(list(zip(*[(x*e).c for e in es])),Q(1))

def mul_all(xs):
    v=E(1)
    for x in xs:v*=x
    return v

guard={
 'z': z, 'kappa':kap, 'beta':beta, 'h(P)':h(P), 'product D(x_i)':mul_all(d(y) for y in x),
 'Vandermonde':mul_all(x[j]-x[i] for j in range(6) for i in range(j)),
 'b_6': b[5],
 'head four-axis determinant':determinant([[E(1)]*4,x[:4],[y*y for y in x[:4]],q[:4]],E(1)),
}
actual=failure/(4*z**4)
guard['actual quadratic residual']=actual
for name,y in guard.items():
    a=nm(y)
    assert a
    pp=101
    nn=a
    val=0
    while nn.numerator%pp==0:nn/=pp;val+=1
    while nn.denominator%pp==0:nn*=pp;val-=1
    unit=nn.numerator*pow(nn.denominator,-1,pp)%pp
    print(name, 'norm:',a if len(str(a))<120 else f'{len(str(a.numerator))}/{len(str(a.denominator))} digits',
          'v101, unit mod 101:', val,unit)

def aadd(x,y): return x[0]+y[0],x[1]+y[1]
def amul(x,y):
    a=[i*j for i in x for j in y]
    return min(a),max(a)
def ac(x):return x,x
def peval(c,x):
    y=ac(Q(0))
    for a in reversed(c):y=aadd(ac(a),amul(x,y))
    return y
zb=(lo,hi)
for _ in range(180):
    m=sum(zb)/2
    if Z(m)<0:zb=m,zb[1]
    else:zb=zb[0],m
ub=(Q(1,2),Q(7,10))
for _ in range(170):
    m=sum(ub)/2
    L,U=peval([8*m*m-344*m+216,440*m-280,21-33*m],zb)
    if U<0:ub=m,ub[1]
    elif L>0:ub=ub[0],m
    else:break
normdef=nm(actual)
bound=aadd(peval(actual.c[:3],zb),amul(ub,peval(actual.c[3:],zb)))
assert bound[0]*bound[1]>0
Qden=10**9
l=bound[0]*Qden
h=bound[1]*Qden
print('degree-at-most-six actual residual norm:',normdef)
print('actual quadratic residual rational bracket:',Q(l.numerator//l.denominator,Qden),
      Q(h.numerator//h.denominator+1,Qden))
for name,Bx in (('z',zb),('u',ub)):
    l,h=(y*10**12 for y in Bx)
    print(name,'tight rational bracket:',Q(l.numerator//l.denominator,10**12),
          Q(h.numerator//h.denominator+1,10**12))
