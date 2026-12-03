#!/usr/bin/env python3
from hashlib import sha256
from pathlib import Path
import sys

base=Path(sys.argv[1]).resolve()if len(sys.argv)==2 else Path(__file__).resolve().parents[1]
leaf=base/"dirk14-three-copy-diffuse-generic-regular-sixth-cap"
manifest=(leaf/"SHA256SUMS").read_bytes()
assert sha256(manifest).hexdigest()=="6f853dde3338bb10305ef870b68ed036dd3a1e8451c3728aba995e7dccd5d9a2"
for ln in manifest.decode().splitlines():
    dig,name=ln.split(maxsplit=1)
    assert sha256((leaf/name).read_bytes()).hexdigest()==dig
from flint import fmpq_mpoly_ctx,fmpq
ctx=fmpq_mpoly_ctx.get(('r','t','u'),ordering='degrevlex')
pr,pt,pu=ctx.gens()
p1=ctx.constant(1);p0=ctx.constant(0)
class K:
    __slots__=("n","d")
    def __init__(self,n=0,d=1,red=True):
        if isinstance(n,K):self.n,self.d=n.n,n.d;return
        if isinstance(n,(int,fmpq)):n=ctx.constant(n)
        if isinstance(d,(int,fmpq)):d=ctx.constant(d)
        assert d
        if not n:self.n,self.d=p0,p1;return
        if red and not d.is_constant():
            g=n.gcd(d)
            if not g.is_constant():n=n/g;d=d/g
        c=d.leading_coefficient()
        if c!=1:n=n/c;d=d/c
        self.n,self.d=n,d
    def __add__(a,b):
        if not isinstance(b,K):return a+K(b)
        if not a.n:return b
        if not b.n:return a
        if a.d==b.d:return K(a.n+b.n,a.d)
        h=a.d.gcd(b.d)
        d1=a.d/h;d2=b.d/h
        return K(a.n*d2+b.n*d1,a.d*d2)
    __radd__=__add__
    def __neg__(a):return K(-a.n,a.d,False)
    def __sub__(a,b):return a+-K(b)
    def __rsub__(a,b):return K(b)+-a
    def __mul__(a,b):
        if not isinstance(b,K):return a*K(b)
        if not a.n or not b.n:return Z
        g=a.n.gcd(b.d);h=b.n.gcd(a.d)
        return K((a.n/g)*(b.n/h),(a.d/h)*(b.d/g),False)
    __rmul__=__mul__
    def __invert__(a):return K(a.d,a.n,False)
    def __truediv__(a,b):return a*(~K(b))
    def __rtruediv__(a,b):return K(b)*(~a)
    def __bool__(a):return bool(a.n)
    def __pow__(a,j):
        if j<0:return (~a)**(-j)
        return K(a.n**j,a.d**j,False)
    def __eq__(a,b):
        b=K(b)
        return a.n==b.n and a.d==b.d
    def __repr__(a):return f'({a.n})/({a.d})'
Z,O=K(0),K(1)
r,u=map(K,(pr,pu))
t=r**3*(r-2)*(u-1)/(6*(r-u)*(2*r-1))
def add(A,B):
    T=[A[i]+B[i] if i<len(A) and i<len(B) else A[i] if i<len(A) else B[i] for i in range(max(len(A),len(B)))]
    return trim(T)
def sc(A,c):
    return trim([c*a for a in A])
def sub(A,B):return add(A,sc(B,-1))
def mul(A,B):
    if not A or not B:return []
    T=[0]*(len(A)+len(B)-1)
    for i,a in enumerate(A):
        for j,b in enumerate(B):
            T[i+j]=T[i+j]+a*b
    return trim(T)
def trim(A):
    while A and not A[-1]:A.pop()
    return A
def val(A,z):
    x=0
    for a in reversed(A):x=x*z+a
    return x
def J(A):return [0]+[fmpq(a,i+1) if isinstance(a,int) else a/(i+1) for i,a in enumerate(A)]
def sh(A):
    return [0]+A
def dz(A):return [j*A[j]for j in range(1,len(A))]
def hull(xs):
    T=[1]
    for x in xs:T=mul(T,[-x,1])
    return T
def dot(a,b):
    return sum(x*y for x,y in zip(a,b))
def lit(xs,targets):
    out=[]
    for i,x in enumerate(xs):
        p=hull(xs[:i]+xs[i+1:])
        out=add(out,sc(p,targets[i]/val(p,x)))
    return out
def taps(xs,targets):
    out=[]
    for i,x in enumerate(xs):
        p=hull(xs[:i]+xs[i+1:])
        out.append(dot(p,targets)/val(p,x))
    return out
def divmonic(A,x): # divide by Y-x, assert empty remainder
    T=list(A)
    out=[0]*(len(A)-1)
    for i in range(len(A)-1,0,-1):
        out[i-1]=T[i]
        T[i-1]=T[i-1]+x*T[i]
    assert not T[0]
    return trim(out)

a=(r**3/6-t)/(r-1);b=(r**3/3-r*r/2+t)/(r*(r-1))
R0=[r-a-b,a,b]
d3K=lit([O,r],[3*O/2,(a+b*r**3-r**4/4)/t])
m0K=lit([O,r],[O/2,a/(6*t)+b])
pK=lit([Z,O,r],[Z,O/6,t])
F3=hull([Z,O,r])
Fu=val(F3,u);cf=val(J(F3),u)/Fu;tf=(val(d3K,u)-1-r)/Fu
P3=val(pK,u)
lc=tf
lb=pK[2]-val(m0K,u)+cf-tf*P3
la=val(J(pK),u)-cf*P3
assert not lc
l=Z;c=Z


class E:
    __slots__=("a","b")
    def __init__(self,a=0,b=0):
        if isinstance(a,E):self.a,self.b=a.a,a.b
        else:self.a,self.b=K(a),K(b)
    def __add__(a,b):
        if not isinstance(b,E):b=E(b)
        return E(a.a+b.a,a.b+b.b)
    __radd__=__add__
    def __neg__(a):return E(-a.a,-a.b)
    def __sub__(a,b):return a+-E(b)
    def __rsub__(a,b):return E(b)+-a
    def __mul__(a,b):
        if not isinstance(b,E):b=E(b)
        if not a.b:return E(a.a*b.a,a.a*b.b)
        if not b.b:return E(a.a*b.a,a.b*b.a)
        p=a.b*b.b
        return E(a.a*b.a-c*p,a.a*b.b+a.b*b.a-l*p)
    __rmul__=__mul__
    def __invert__(a):
        if not a.b:return E(~a.a)
        A=a.a-a.b*l
        N=a.a*A+c*a.b*a.b
        return E(A/N,-a.b/N)
    def __truediv__(a,b):return a*(~E(b))
    def __rtruediv__(a,b):return E(b)*(~a)
    def __bool__(a):return bool(a.a) or bool(a.b)
    def __pow__(a,j):
        if j<0:return (~a)**(-j)
        x=E(1)
        while j:
            if j&1:x=x*a
            j>>=1
            if j:a=a*a
        return x
    def __eq__(a,b):
        b=E(b)
        return a.a==b.a and a.b==b.b
    def __repr__(a):return f'{a.a} + k*{a.b}'
r,t,u,a,b=map(E,(r,t,u,a,b))
R0=list(map(E,R0))
z0,o=E(0),E(1)
g=E(-la/lb)
d3=list(map(E,d3K));m0=list(map(E,m0K))
xs=[z0,o,r,u];gs=[z0,o/6,t,g]
R1=taps(xs,[u,u*u/2,u**3/3+g,u**4/4+g*val(d3,u)])
assert dot(R1,gs)==g*val(m0,u)
d4=lit(xs[1:],[9*o/5,(a+b*r**4-r**5/5)/t,(dot(R1,[x**4 for x in xs])-u**5/5)/g])
m1=lit(xs[1:],[o/2,a/(6*t)+r*b,dot(R1,[x*y for x,y in zip(xs,gs)])/g])
F4=hull(xs)
p=lit(xs,gs)
def SC(f,extra=None):
    T=[]
    for a,D in zip(f,[[],[],[o],d3,d4,extra or []]):
        T=add(T,sc(D,a))
    return T
def Jstar(f):
    return sub(J(sh(f)),sh(J(f)))
def Tstar(f,extra=None):
    return sub(SC(sh(f),extra),sh(SC(f,extra)))
J0=Jstar(p)
S0=add(sub(Tstar(p),m1),sh(m0))
B2=SC(F4)
P0=mul(J(p),mul(S0,S0))
P1=mul(mul(J0,S0),sub(SC(p),m0))
PF=sub(mul(J(F4),S0),mul(J0,B2))
PC=add(J0,mul(S0,p))
E4=sub(mul(F4,sub(P0,P1)),mul(PF,PC))

E4=divmonic(divmonic(divmonic(divmonic(E4,z0),z0),z0),z0)
for x in (o,r,u):E4=divmonic(divmonic(E4,x),x)

assert len(E4)==3
A,B,C=E4[2],E4[1],E4[0]
assert B*B==4*A*C
v=-B/(2*A)
gv=-val(J0,v)/val(S0,v)



xx=xs+[v];gg=gs+[gv]
values=[v,v*v/2,v**3/3+gv,v**4/4+gv*val(d3,v),v**5/5+gv*val(d4,v)]
T=taps(xx,values)

assert dot(T,gg)==gv*val(m0,v)
assert dot(T,[x*h for x,h in zip(xx,gg)])==gv*val(m1,v)

D5=lit(xx[1:],[2*o,(dot(R0,[x**5 for x in xs])-r**6/6)/t,
                   (dot(R1,[x**5 for x in xs])-u**6/6)/g,
                   (dot(T,[x**5 for x in xx])-v**6/6)/gv])
M2=lit(xx[1:],[o/2,dot(R0,[x*x*h for x,h in zip(xs,gs)])/t,
                   dot(R1,[x*x*h for x,h in zip(xs,gs)])/g,
                   dot(T,[x*x*h for x,h in zip(xx,gg)])/gv])

P=lit(xx,gg)
Q=lit(xx,[x*h for x,h in zip(xx,gg)])
J0,J1=Jstar(P),Jstar(Q)
S0=add(sub(Tstar(P,D5),m1),sh(m0))
S1=add(sub(Tstar(Q,D5),M2),sh(m1))
Delta=sub(mul(J0,S1),mul(J1,S0))

for x in (z0,z0,z0,o,r,u,v,v,v):Delta=divmonic(Delta,x)
assert len(Delta)==1 and Delta[0]


alpha=P[4];rho=M2[3]-m1[2];assert Delta[0]==alpha*rho/30

def unit_ratio(a,b):
    q,r0=divmod(a,b)
    assert not r0 and q.is_constant() and q
def factor(pol,d):
    xs=[f for f,m in pol.factor()[1] if f.total_degree()==d]
    assert len(xs)==1
    return xs[0]
r1=r;u1=u
R0p=pr**10*(pr-2)**6*(pr+1)**4*(2*pr-1)**6
unit_ratio(la.n.resultant(lb.n,2),R0p)
lmn=K(lb.n.subs({"r":-1}),lb.d.subs({"r":-1}))
assert lmn==-K(pu)*(K(pu)**2+2)/(12*(K(pu)-1)*(K(pu)+1))
print("Original third pole: unique live height from its linear mark; all coefficient zeros excluded.")

P7=factor(v.a.d,7)
L1=(pr**2-pr+1)*pu-pr*(pr+1)
L2=(pr+1)*pu-3*pr
L3=2*(pr+1)-3*pu
T0=2*pr-pu**2
unit_ratio(A.a.n, L1*pr**2*L2**2*L3**3*P7**2)
unit_ratio(C.a.n, L1*pr**4*pu**2*L2**4*L3**5*T0**2)
unit_ratio(P7.compose(pu**2/2,pt,pu),pu**4*(pu-2)**3*(pu-1)**3)
print("Divided fourth eliminant: live leading coefficient once the three earlier monomial matches are excluded.")

Jv=val(Jstar(p),v)
S0v=val(add(sub(Tstar(p),m1),sh(m0)),v)
aT=val(SC(F4),v)/val(F4,v)
aJ=val(J(F4),v)/val(F4,v)
b0=val(J(p),v)-aJ*val(p,v)
b1=val(SC(p),v)-val(m0,v)+aJ-aT*val(p,v)
b2=aT
Hp=factor(gv.a.d,9)
H1=factor(S0v.a.n,7)
H2=factor(gv.a.n,7)
H16=factor(b2.a.n,14)
unit_ratio(S0v.a.n,pu*T0*H1*Hp*pr**2*L2**2*L3**3)
unit_ratio(Jv.a.n,H1*H2*T0**3*pu**4*L2**4*pr**5*L3**5)
assert not ((b1+2*b2*gv).a.n%H1)
assert not (b0+b1*gv+b2*gv*gv)
unit_ratio(b2.a.n,Hp*H16*P7**2)
unit_ratio(gv.a.d,Hp*P7**3)
rho=M2[3]-m1[2]
assert Delta[0]==P[4]*rho/30
unit_ratio(rho.a.n,P7**2)
rho_extra=la.n/(pu**3)
unit_ratio(rho.a.d,(pu-1)*(pr-pu)*rho_extra*H2)
from flint import fmpq_poly as fp
def coeffsR(f):
    q=[fmpq(0)]*(int(f.degrees()[0])+1)
    for (i,j,k),c in f.terms():
        assert j==0 and k==0
        q[int(i)]+=c
    return fp(q)
class L:
    def __init__(a,x=0):
        if isinstance(x,L):a.x=x.x
        elif isinstance(x,fp):a.x=x%modulus
        elif isinstance(x,(int,fmpq)):a.x=fp([x])%modulus
        else:a.x=fp(x)%modulus
    def __bool__(a):return bool(a.x)
    def __repr__(a):return str(a.x)
    def __eq__(a,b):return a.x==L(b).x
    def __add__(a,b):return L(a.x+L(b).x)
    __radd__=__add__
    def __neg__(a):return L(-a.x)
    def __sub__(a,b):return a+-L(b)
    def __rsub__(a,b):return L(b)+-a
    def __mul__(a,b):return L(a.x*L(b).x)
    __rmul__=__mul__
    def __invert__(a):
        assert a
        g,s,t=a.x.xgcd(modulus)
        assert g.degree()==0
        return L(s/g[0])
    def __truediv__(a,b):return a*(~L(b))
    def __rtruediv__(a,b):return L(b)*(~a)
    def __pow__(a,n):
        n=int(n)
        if n<0:return (~a)**(-n)
        x=L(1)
        while n:
            if n&1:x=x*a
            n>>=1
            if n:a=a*a
        return x
def divrem(a,b):
    a=list(a); q=[L(0)]*max(0,len(a)-len(b)+1)
    inv=~b[-1]
    while len(a)>=len(b):
        k=len(a)-len(b); c=a[-1]*inv; q[k]=c
        for j,x in enumerate(b):a[k+j]=a[k+j]-c*x
        a=trim(a)
    return trim(q),a
def gc(a,b):
    while b:a,b=b,divrem(a,b)[1]
    return sc(a,~a[-1])


# Finite intersections of true scalar-polar factors and the extra fourth
# height coefficient. Entire irreducible quotient fields are checked.
def live_factors(F,G):
    out=[]
    for q,m in F.resultant(G,2).factor()[1]:
        mod=coeffsR(q)
        if mod.degree()==1 and -mod[0]/mod[1] in (0,fmpq(1,2),2):
            continue
        out.append(mod)
    return out
def cm(poly):
    cs=[L(0)]*(int(poly.degrees()[2])+1)
    for (i,j,k),a in poly.terms():
        assert j==0
        cs[int(k)]=cs[int(k)]+a*L([0,1])**int(i)
    return trim(cs)
def eval_rat(Kq,x):
    den=val(cm(Kq.d),x)
    assert den
    return val(cm(Kq.n),x)/den

decs=[]
which=[]
for branch, (f,h) in enumerate(((Hp,H1),(Hp,H2),(H1,H16))):
    moduli=live_factors(f,h)
    assert sorted(m.degree()for m in moduli)==([1,10] if branch!=1 else [1,2,4,4])
    for modulus in moduli:
        gcd=gc(cm(f),cm(h))
        R=L([0,1])
        if modulus.degree()==1:
            assert R==-1
            assert len(gcd)>=2 and all(not x for x in gcd[:-1])
            continue
        assert len(gcd)==2
        U=-gcd[0]/gcd[1]
        V=eval_rat(v.a,U)
        if modulus.degree()==10:
            decs.append((modulus,U.x))
            ys=[L(0),L(1),R,U,V]
            assert all(a!=b for i,a in enumerate(ys)for b in ys[i+1:])
            assert not val(cm(Hp),U) and val(cm(H2),U)
            assert eval_rat(A.a,U)
            assert all(not eval_rat(x.a,U)for x in (Jv,S0v,b2,b1))
            assert eval_rat(b0.a,U)
        elif modulus.degree()==2:
            assert V==U
        elif modulus.degree()==4:
            assert V in (L(1),R)
            which.append(V==1)
        else:
            raise AssertionError(modulus)
assert len(decs)==2 and decs[0]==decs[1] and sorted(which)==[False,True]
print("All actual fourth polar intersections: collisions or the same decic with nonzero original constant and zero linear/quadratic terms.")

# Erased v: solve from its literal G-normalized earlier taps and self.
TN=taps(xs,[Z,Z,o,val(d3,v)])
Sv=val(m0,v)-dot(TN,gs)
D5e=lit(xx[1:],[2*o,(dot(R0,[x**5 for x in xs])-r**6/6)/t,
                        (dot(R1,[x**5 for x in xs])-u**6/6)/g,
                        dot(TN,[x**5 for x in xs])])
M2e=lit(xx[1:],[o/2,dot(R0,[x*x*h for x,h in zip(xs,gs)])/t,
                        dot(R1,[x*x*h for x,h in zip(xs,gs)])/g,
                        dot(TN,[x*x*h for x,h in zip(xs,gs)])+v*v*Sv])
Pz=lit(xs,[(x-v)*h for x,h in zip(xs,gs)])
j0,j1=Jstar(F4),Jstar(Pz)
s0=Tstar(F4,D5e)
s1=add(sub(Tstar(Pz,D5e),M2e),add(sc(m1,v),sub(sh(m1),sc(sh(m0),v))))
DE=sub(mul(j0,s1),mul(j1,s0))
pred=sc(hull([z0,z0,z0,o,r,u,v,v,v]),rho/30)
RR=sub(DE,pred)
assert all(not (x.a.n%Hp) for x in RR)
print("At a live or erased fourth contact the exact raw sixth determinant excludes every separated next row.")
