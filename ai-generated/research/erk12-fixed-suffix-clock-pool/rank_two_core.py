"""Double-pole moment and four-point primitive gates for the fixed suffix."""
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
from runpy import run_path

old=run_path(str(Path(__file__).with_name("quartic_rank_three.py")))
w,solve=old["w"],old["solve"]
r,a=29,11
assert (5*a*a-5*a+1)%r==0
def rat(x):
    return x.numerator*pow(x.denominator,-1,r)%r
def mod(x):
    x=w.K.c(x)
    return (rat(x.u)+a*rat(x.v))%r
def ev(p,x):
    v=0
    for c in reversed(p): v=(v*x+c)%r
    return v
def mul(A,B):
    out=[0]*(len(A)+len(B)-1)
    for i,x in enumerate(A):
        for j,y in enumerate(B): out[i+j]=(out[i+j]+x*y)%r
    return out
def divmonic(P,Q):
    P=P.copy(); H=[0]*(len(P)-len(Q)+1)
    for j in range(len(H)-1,-1,-1):
        H[j]=P[j+len(Q)-1]
        for i,v in enumerate(Q): P[j+i]=(P[j+i]-v*H[j])%r
    return H,P[:len(Q)-1]

D=[rat(F(363,722)),rat(F(-531,361)),1]; T=mul(D,D)
p,c,b=[list(map(mod,x)) for x in (w.p,w.c8,w.b8)]
assert all(ev(T,s) for s in c)
t=c[5]; assert t==7
rows,rhs=[],[]
for j in range(4):
    H,N=divmonic([0]*j+mul(p,p),T)
    rows.append(N)
    known=b[0]*pow(c[0],j,r)*mod(w.rho)**2*pow(ev(T,c[0]),-1,r)
    known+=b[7]*mod(w.lam)**2*pow(ev(T,1),-1,r)
    rhs.append((known-sum(x*pow(i+1,-1,r) for i,x in enumerate(H)))%r)
det,I=solve(rows,rhs,r); assert det==23
for j in range(4,16):
    I.append((pow(j-3,-1,r)-sum(x*I[j-4+i] for i,x in enumerate(T[:-1])))%r)
def residual(exclude=()):
    return [(m-sum(bi*pow(ci,j,r)*pow(ev(T,ci),-1,r)
                   for i,(ci,bi) in enumerate(zip(c,b)) if i not in exclude))%r
            for j,m in enumerate(I)]
def shifted(L,x):
    return [(L[j+2]-x*L[j+1])%r for j in range(14)]
def nodal(Z,n):
    det,q=solve([[Z[i+j] for j in range(n)] for i in range(n)],[-Z[i+n] for i in range(n)],r)
    return det,q+[1]

Z=shifted(residual(),t)
d6,q6=nodal(Z,6)
assert d6==27 and sum(x*Z[j+6] for j,x in enumerate(q6))%r==11
d7,q7=nodal(Z,7)
assert d7==7 and q7==[10,5,28,18,1,27,27,1]

# The same product on any linearly supplied roots and up to two Frobenius orbits.
def powers(poly,stop):
    n=len(poly)-1; out=[[1]+[0]*(n-1)]
    for _ in range(stop):
        v=out[-1]
        out.append([(a-v[-1]*b)%r for a,b in zip([0]+v[:-1],poly[:-1])])
    return out

def product(M,linear,S0,T0):
    ds,dt=len(S0)-1,len(T0)-1
    dim=ds*dt
    S,T=powers(S0,2*ds-2),powers(T0,2*dt-2)
    table={}
    for i in range(dim):
        a,b=divmod(i,dt)
        for j in range(dim):
            c,d=divmod(j,dt)
            table[i,j]=[(dt*k+l,u*v%r) for k,u in enumerate(S[a+c]) if u
                        for l,v in enumerate(T[b+d]) if v]
    def field(x): return (x%r,)+(0,)*(dim-1)
    one,zero=field(1),field(0)
    def add(A,B): return tuple((x+y)%r for x,y in zip(A,B))
    def sc(c,A): return tuple(c*x%r for x in A)
    def sub(A,B): return add(A,sc(-1,B))
    def fm(A,B):
        out=[0]*dim
        for i,u in enumerate(A):
            if u:
                for j,v in enumerate(B):
                    if v:
                        for k,z in table[i,j]: out[k]+=u*v*z
        return tuple(x%r for x in out)
    def fpow(x,n):
        v=one
        while n:
            if n&1: v=fm(v,x)
            x=fm(x,x); n//=2
        return v
    def fev(poly,x):
        v=zero
        for c in reversed(poly): v=add(fm(v,x),field(c))
        return v
    roots=[field(x) for x in linear]
    for i,n in [(dt,ds),(1,dt)]:
        if n==1: continue
        v=tuple(int(i==j) for j in range(dim)); ini=v
        for _ in range(n):
            roots.append(v); v=fpow(v,r)
        assert v==ini
    assert len(roots)==len(set(roots))==8
    fact=[one]
    for x in roots:
        tmp=[zero]*(len(fact)+1)
        for i,v in enumerate(fact):
            tmp[i]=sub(tmp[i],fm(x,v)); tmp[i+1]=add(tmp[i+1],v)
        fact=tmp
    assert fact==list(map(field,M))

    pvalues=[fev(p,x) for x in roots]
    dvalues=[fev(D,x) for x in roots]
    xpowers=[list(fpow(x,j) for j in range(6)) for x in roots]
    cof={}
    for J in combinations(range(8),3):
        x,y,z=(roots[i] for i in J)
        v=fm(fm(sub(y,x),sub(z,x)),sub(z,y))
        for i in J: v=fm(v,pvalues[i])
        cof[J]=v
    prod=one
    for J in combinations(range(8),4):
        for last in J:
            x,y,z=(roots[i] for i in J if i!=last)
            s1=add(add(x,y),z)
            s2=add(add(fm(x,y),fm(x,z)),fm(y,z)); s3=fm(fm(x,y),z)
            det=zero
            for j,i in enumerate(J):
                A=xpowers[i]
                val=add(sub(sc(12,A[5]),sc(15,fm(s1,A[4]))),
                        sub(sc(20,fm(s2,A[3])),sc(30,fm(s3,A[2]))))
                co=fm(dvalues[i],cof[tuple(k for k in J if k!=i)])
                det=add(det,sc((-1)**(j+3),fm(val,co)))
            prod=fm(prod,det)
    assert all(x==0 for x in prod[1:])
    return prod[0]

assert product(mul([-t,1],q7),[t],[12,0,5,1],[-4,-2,4,-7,1])==7
print("Rank-two core mod29: eight-label residual 11; four-root determinant product 7.")

Loff=residual((5,6))
assert sum(x*Loff[i+1] for i,x in enumerate(q7))%r==23
x=3*t*pow(2,-1,r)%r
dx,qx=nodal(shifted(Loff,x),7)
assert x==25 and dx==13 and qx==[3,26,8,24,15,4,0,1]
assert product(mul([-x,1],qx),[x,28,16,14],[0,1],[-4,-6,13,0,1])==24
print("Rank-two pure raw indicator mod29: short residual 23; forced-node four-root product 24.")
