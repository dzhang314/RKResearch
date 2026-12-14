
# Run after helper, (4,6) geometry, and one-omission bridge setup prefixes.
# MOD23_SOURCE supplies only the earlier universal pair polynomial circuit.
# Make clock-polynomial CM over Q.
Q,a,b,z,x=ring('a,b,z,x',s.QQ)
e=dict(mul=mul,factorial=factorial,cs=[0,a,b,z,x],lam=Q.one)
pair=MOD23_SOURCE.split("\nPi=[1]\n",1)[1].split("\neco=[1]",1)[0]
exec("Pi=[1]\n"+"\n".join(t for t in pair.splitlines() if not t.startswith("print(")),e)
CM=e['CU'].exquo((a*b*(a-b))**2*b*z*(a-b)*(a-z)**2*(a-x)*(b-z))
# First reduce in Q[s,v,z,x][a]/(a²-sa+v).
F,ss,vv,zz,xx=ring('ss,vv,zz,xx',s.QQ)
E,pr=quadratic(F,ss,vv)
c=[E(0,1),E(ss,-1),E(zz),E(xx)]
powrs=[]
for j,u in enumerate(c):
 w=[E(1)]
 for _ in range(max(m[j] for m in CM)):w.append(w[-1]*u)
 powrs.append(w)
res=sum(E(v)*powrs[0][a]*powrs[1][b]*powrs[2][z]*powrs[3][x] for (a,b,z,x),v in CM.items())
poly=res.norm()
# Substitute Cramer's rule only after early quadratic reduction.
K,X2,Z2=ring('X2,Z2',s.QQ)
def insert(v):return K.from_expr(v.subs({X:X2.as_expr(),Z:Z2.as_expr()}))
dd=insert(Delta).exquo(X2-1); us=insert(NS).exquo(X2-1); vs=insert(NV).exquo(X2-1)
p=max(m[0]+m[1] for m in poly)
pw=[[u**i for i in range(n+1)] for u,n in [(us,poly.degree(0)),(vs,poly.degree(1)),(Z2,poly.degree(2)),(X2,poly.degree(3)),(dd,p)]]
cn=sum(K(v)*pw[0][i]*pw[1][j]*pw[2][k]*pw[3][l]*pw[4][p-i-j] for (i,j,k,l),v in poly.items())
g=cn.gcd(dd**p); cn=cn.exquo(g)
assert (cn.degree(0),cn.degree(1))==(19,24)

cp=s.Poly(cn.as_expr().subs({X2.as_expr():X,Z2.as_expr():Z}),X,Z,domain=s.QQ).primitive()[1]

M=31
BZ=s.Poly(BB.as_expr(),Z,domain=s.GF(M).poly_ring(X))
CZ=s.Poly(cp.as_expr(),Z,domain=s.GF(M).poly_ring(X))
assert BZ.content()==CZ.content()==1
assert (s.Poly(BB.as_expr(),X,Z,modulus=M).degree(X),BZ.degree())==(9,14)
assert (s.Poly(cp.as_expr(),X,Z,modulus=M).degree(X),CZ.degree())==(19,24)
A2,C2=[s.Poly(v.as_expr().subs(X,2),Z,modulus=M) for v in (BB,cp)]
assert (A2.degree(),C2.degree())==(14,24) and A2.gcd(C2).degree()==0

import numpy as np
N=31
iz=np.zeros(0,dtype=np.int64);it=np.array([1],dtype=np.int64)
def tr(a):return np.trim_zeros(a,'b')
def plu(a,b):
    if len(a)<len(b):a,b=b,a
    c=a.copy();c[:len(b)]+=b
    return tr(c%N)
def mult(a,b):
    if len(a) and len(b):
        assert min(len(a),len(b))*(N-1)**2<2**63
        return tr(np.convolve(a,b)%N)
    return iz
def divnp(a,b):
    a=a.copy();piv=pow(int(b[-1]),-1,N)
    c=np.zeros(max(0,len(a)-len(b)+1),dtype=np.int64)
    for j in range(len(c)-1,-1,-1):
        c[j]=(int(a[j+len(b)-1])*piv)%N
        a[j:j+len(b)]=(a[j:j+len(b)]-c[j]*b)%N
    return tr(c),tr(a)
def gcdnp(a,b):
    while len(b):a,b=b,divnp(a,b)[1]
    return a
def cv31(v):
    n,d=map(int,s.sympify(v).as_numer_denom())
    return n*pow(d,-1,N)%N
def finite(f0):
    ff=np.array(f0[::-1],dtype=np.int64);n=len(ff)-1
    assert ff[-1]==1
    W=max(45,2*n+2)
    assert W*(N-1)**2<2**63
    pt=np.zeros((n,W),dtype=np.int64);pt[0,0]=1
    for j in range(1,W):
        pt[1:,j]=pt[:-1,j-1]
        pt[:,j]=(pt[:,j]-pt[-1,j-1]*ff[:-1])%N
    class F:
        def __init__(self,q=0):
            if type(q) is F:self.v=q.v
            elif isinstance(q,np.ndarray):self.v=q
            else:
                self.v=np.zeros(n,dtype=np.int64);self.v[0]=cv31(q)
        @staticmethod
        def poly(q):
            assert len(q)<=W
            return F((pt[:,:len(q)]@q)%N) if len(q) else F(0)
        def __bool__(a):return bool(a.v.any())
        def __add__(a,b):return F((a.v+F(b).v)%N)
        __radd__=__add__
        def __neg__(a):return F((-a.v)%N)
        def __sub__(a,b):return a+-F(b)
        def __rsub__(a,b):return F(b)+-a
        def __mul__(a,b):return F.poly(mult(a.v,F(b).v))
        __rmul__=__mul__
        def __eq__(a,b):return bool(np.all(a.v==F(b).v))
        def __pow__(a,k):
            u=F(1)
            while k:
                if k&1:u=u*a
                a=a*a;k//=2
            return u
        def inv(a):
            g,h=ff,tr(a.v);u,v=iz,it
            while len(h):
                q,r=divnp(g,h);g,h=h,r
                u,v=v,plu(u,-mult(q,v))
            assert len(g)==1
            return F.poly(tr((u*pow(int(g[0]),-1,N))%N))
        def __truediv__(a,b):return a*F(b).inv()
        def __rtruediv__(a,b):return F(b)*a.inv()
    F.gen=F(pt[:,1])
    keys={n//k for k in s.factorint(n)}
    y=F.gen
    for i in range(1,n+1):
        y=y**31
        if i in keys:assert len(gcdnp(ff,tr((y-F.gen).v)))==1
    assert y==F.gen
    return F

def trim(v):
    while v and not v[-1]:v.pop()
    return v
def qr(a,b):
    a=a.copy();q=[b[-1]*0]*max(0,len(a)-len(b)+1);dv=1/b[-1]
    while a and len(a)>=len(b):
        k=len(a)-len(b);q[k]=a[-1]*dv
        for j,c in enumerate(b):a[k+j]-=q[k]*c
        trim(a)
    return trim(q),a
def gcd(a,b):
    while b:a,b=b,qr(a,b)[1]
    return [u/a[-1] for u in a] if a else []
def val(v,x):
    a=0
    for u in reversed(v):a=a*x+u
    return a
def put(f,K,x):
    f=s.Poly(f,Z)
    return trim([K.poly(np.array([cv31(c) for c in reversed(s.Poly(f.nth(i),X).all_coeffs())],
                                 dtype=np.int64)) for i in range(f.degree()+1)])
def evalpoly(P,E,c):
    a=[]
    for j,x in enumerate(c):
        pp=[E(1)]
        for _ in range(P.degree(j)):pp.append(pp[-1]*x)
        a.append(pp)
    return sum(int(v)*a[0][i]*a[1][j]*a[2][k]*a[3][l] for (i,j,k,l),v in P.items())

FACS=[[1,21],[1,20,16],[1,6,8,4,28,12,14,29,1,27,0,9,13],[1,25,4,22,16,27,0,13,14,11,25,24,4,27],[1,3,12,0,26,20,25,19,23,7,20,19,17,21,25,8,0,2,1,26,7,22,7,14,11,15,8,25,26,27,6,15,21,6,2,10,13,10],[1,15,15,26,7,30,6,26,4,0,5,9,10,22,8,28,0,12,23,25,2,18,30,20,30,4,17,1,0,8,2,8,7,6,7,23,28,23,4,23,12,13,4,19,27,6,23,21,9,28,11,15,28,28,26,14],[1,27,1,8,21,11,29,6,17,11,12,11,5,15,30,23,28,11,18,13,5,12,8,19,1,2,24,21,15,7,13,23,11,12,6,26,20,4,17,12,23,20,11,17,17,12,6,19,17,29,23,16,8,15,10,25,25,7,0,10,13,10,26,16,30,29,7,2,10,22,30,27,30,5,4,27,25,8,22,9,23,2,21,17,3,0,4,0,9,29,2,17,20,1,26,16,19,8,28,20,23,16,4,21,2,1,4,21,9,4,22,6,27,2,17,20,6,0,17,14,2,23,18,28,21,0,22,8,5,3,5,3,23,0,10,24,12,18,17,9,7]]
guards=[Delta,X,Z,X-Z,X-1,Z-1,NV,Delta*X**2-NS*X+NV,Delta*Z**2-NS*Z+NV,NS**2-4*Delta*NV]
count=0
for f in FACS:
    K=finite(f);r=K.gen
    g=gcd(put(BB.as_expr(),K,r),put(cp.as_expr(),K,r))
    assert len(g)==2
    t=-g[0];assert all(val(put(j,K,r),t) for j in guards)
    D=val(put(Delta,K,r),t)
    S,V=val(put(NS,K,r),t)/D,val(put(NV,K,r),t)/D
    E,pr=quadratic(K,S,V)
    a,b,x,z=E(0,1),E(S,-1),E(r),E(t)
    c=[E(0),a,b,z,x]
    assert pr(c[i]-c[j] for i in range(5) for j in range(i)).norm()
    m,p,h,W=pair_data(c,pr)
    e1=a+b+x+z;e2=a*b+(a+b)*(x+z)+x*z;e3=a*b*(x+z)+x*z*(a+b)
    Wxx=(154-156*e1+150*e2-120*e3)/(720*pr(x-y for y in c[:4]))
    T=m[4]*(1-x)-Wxx;L=(1-z)*T
    U=(x-b)*T+(z-b)*Wxx-(6*(a+2*x+z)-14)*L
    v=a*W(1,2)
    om=L*(b*(a-b)*m[2]**2*p**3+720*(1-z)*(x-b)*v**2*W(2,3))+U*p**2*v*m[2]
    cm=evalpoly(CM,E,(a,b,z,x))
    assert cm.p*om.q-cm.q*om.p
    count+=len(f)-1
    print("excluded residue degree",len(f)-1,flush=True)
assert count==260

from math import comb
def order_at(P,r,t):
    from collections import defaultdict
    m,n=P.degree(X),P.degree(Z)
    coeff=defaultdict(int)
    for (i,j),v in P.terms():
        ix=[(m-i,1)] if r is None else [(i,1)] if r==0 else [(k,comb(i,k)) for k in range(i+1)]
        iz=[(n-j,1)] if t is None else [(j,1)] if t==0 else [(k,comb(j,k)) for k in range(j+1)]
        for k,a in ix:
            for l,b in iz:coeff[k,l]+=v*a*b
    return min(i+j for (i,j),c in coeff.items() if c)
orders=[(order_at(BB,r,t),order_at(cp,r,t)) for r,t in ((1,0),(1,1),(1,None),(None,None))]
assert orders==[(3,4),(5,8),(3,4),(2,7)]
assert 9*24+14*19-count-sum(a*b for a,b in orders)==144
print("intersection budget 482, excluded modular degree 260, forbidden corner floor 78, at most 144 pairs")
