import sympy as s
from sympy.polys.rings import ring
from math import factorial
P,x,z=ring('x,z',s.QQ)
sx,sz=s.symbols('x z')
alpha=(5*sx-4)/(4*sx-3); beta=(65-78*sx)/(15*(4*sx-3))
gamma=(5*sx-4)/(5*(3*sx-2)); delta=(35-42*sx)/(30*(3*sx-2))
S=(sz**3+beta*sz-delta)/(sz**2-alpha*sz+gamma)
V=gamma*S+delta
D=s.lcm(s.fraction(s.cancel(S-sz))[1],s.fraction(s.cancel(V/sz))[1])
dn=P.from_expr(D); un=P.from_expr(s.cancel(D*(S-sz))); vn=P.from_expr(s.cancel(D*V/sz))
def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b):c[i+j]+=u*v
    return c
coeff=mul(mul([1,-x],[1,-x]),[dn,-un,vn])
q=[P(0)]*5
for j in range(2,7):
    w=[(720//factorial(j))*coeff[6-j]]
    for i in range(2,j):w=mul(w,[i,z-x])
    for i,h in enumerate(w):q[i]+=h

q0,q1,q2,q3,q4=q; w=1-z
h=q1-w*q0;d=q2-w*h;l=h-w*q0;k=q3-w*d
RR=(q4*l*l-d*k*l+q0*k*k).exquo((x-z)**6)
eg=dn*(x+z)**2-un*(x+z)+vn

RE=s.Poly(RR.as_expr(),sz,sx,domain=s.QQ).primitive()[1].as_expr()

import numpy as np
from math import prod
from time import monotonic
MOD=23
zero=np.zeros(0,dtype='int64')
one=np.array([1],dtype='int64')
xp=np.array([0,1],dtype='int64')
def trim(f):return np.trim_zeros(f,'b')
def ap(a,b):
    if not len(a):return b
    if not len(b):return a
    if len(a)<len(b):a,b=b,a
    c=a.copy();c[:len(b)]=(c[:len(b)]+b)%MOD
    return trim(c)
def sp(k,a):
    k=int(k)%MOD
    return zero if not k or not len(a) else (k*a)%MOD
def npoly(a,b):return ap(a,sp(-1,b))
def mp(a,b):
    if not len(a) or not len(b):return zero
    if len(a)==1:return sp(a[0],b)
    if len(b)==1:return sp(b[0],a)
    assert min(len(a),len(b))*(MOD-1)**2<2**63
    return trim(np.convolve(a,b)%MOD)
def pp(a,n):
    u=one
    for i in range(n):u=mp(u,a)
    return u
def intval(q):
    n,d=map(int,q.as_numer_denom())
    return n*pow(d,-1,MOD)%MOD
def p1(f):
    return trim(np.array([intval(c) for c in reversed(s.Poly(f,sx).all_coeffs())],dtype='int64'))
def scalar(v):return zero if not int(v)%MOD else np.array([int(v)%MOD],dtype='int64')
coef=[p1(s.Poly(RE,sz).nth(i)) for i in range(7)]
r=coef[6]
assert len(r)==12
rels=[sp(-1,mp(coef[i],pp(r,5-i))) for i in range(6)]
Az0=(zero,)*6
Az1=(one,)+(zero,)*5
AzZ=(zero,one)+(zero,)*4
def azp(a,b):return tuple(ap(u,v) for u,v in zip(a,b))
def azm(a,b):
    w=[zero]*11
    for i,u in enumerate(a):
        if len(u):
            for j,v in enumerate(b):
                if len(v):w[i+j]=ap(w[i+j],mp(u,v))
    for i in range(10,5,-1):
        if len(w[i]):
            for j,h in enumerate(rels):w[i-6+j]=ap(w[i-6+j],mp(h,w[i]))
    return tuple(w[:6])
def azs(k,a):return tuple(sp(k,u) for u in a)
def az0pol(a):return (a,)+(zero,)*5
def az_eval(f,k):
    out=[zero]*6
    for (i,j),co in s.Poly(f,sx,sz).terms():
        assert j<=k
        out[j]=ap(out[j],sp(intval(co),mp(pp(xp,i),pp(r,k-j))))
    return tuple(out)
lam0=azm(az_eval(D,2),az0pol(r))
alpha=az_eval(s.cancel(D*(S-sz)),3)
beta=azm(lam0,az_eval(s.cancel(D*V/sz),3))
class Biv:
    def __init__(self,a,b=Az0):self.a,self.b=a,b
    @staticmethod
    def cv(a):return a if type(a) is Biv else Biv(az0pol(scalar(a)))
    def __add__(a,b):
        b=Biv.cv(b);return Biv(azp(a.a,b.a),azp(a.b,b.b))
    __radd__=__add__
    def __neg__(a):return Biv(azs(-1,a.a),azs(-1,a.b))
    def __sub__(a,b):return a+-Biv.cv(b)
    def __rsub__(a,b):return Biv.cv(b)+-a
    def __mul__(a,b):
        if type(b) is int:return Biv(azs(b,a.a),azs(b,a.b))
        b=Biv.cv(b);v=azm(a.b,b.b)
        out1=azp(azm(a.a,b.a),azs(-1,azm(beta,v)))
        out2=azp(azp(azm(a.a,b.b),azm(a.b,b.a)),azm(alpha,v))
        return Biv(out1,out2)
    __rmul__=__mul__
    def __pow__(a,n):
        u=Biv.cv(1)
        for i in range(n):u=u*a
        return u
    def norm(a):
        return azp(azp(azm(a.a,a.a),azm(alpha,azm(a.a,a.b))),azm(beta,azm(a.b,a.b)))
    def deg(a):return max(map(len,a.a+a.b))-1
r0=Biv(az0pol(r));x=Biv(az0pol(xp));lam=Biv(lam0)
ya=Biv(Az0,Az1);yb=Biv(alpha)-ya
yz=Biv(azm(az_eval(D,2),AzZ))
yx=lam*x
cs=[Biv.cv(0),ya,yb,yz,yx]
def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b):c[i+j]+=u*v
    return c
def prod(rs):
    t=1
    for q in rs:t=t*q
    return t
print('begin ring arithmetic',flush=True)
Pi=[1]
for y in cs:Pi=mul(Pi,[-y,1])
jcoef=[sum((60//(k-i))*Pi[k]*lam**(k-i-1) for k in range(i+1,6)) for i in range(5)]
J=[sum(q*y**j for j,q in enumerate(jcoef)) for y in cs]
def dif(i,j):
    a,b=cs[i],cs[j]
    return jcoef[1]+jcoef[2]*(a+b)+jcoef[3]*(a*a+a*b+b*b)+jcoef[4]*(a**3+a*a*b+a*b*b+b**3)
a,b,z,x=cs[1:]
U=lam*dif(0,1)**2+120*b*z*x*J[1]
ccc=a*b*(a-b);p=z+x-a
H=120*a*b*J[2]*z*x*(a-z)*(a-x)-b*(a-z)*(a-x)*(U-lam*dif(0,2)**2)-z*x*(a-b)*(U-lam*dif(1,2)**2)
W=lambda i,j:ccc*p*(U-lam*dif(i,j)**2)+H*(cs[i]+cs[j]-a)
Wab,Waz,Wbz=W(1,2),W(1,3),W(2,3)
de=7200*lam*ccc*p
print('scaled pairs',Wab.deg(),Waz.deg(),Wbz.deg(),flush=True)
CU=48*de*J[2]*(a-z)*(a-x)*z*(a-b)*x*Wab
CU-=48*de*J[2]*(a-z)**2*(a-x)*b*x*Waz
CU-=2880*lam*(a-b)*(b-z)*Wab*Wbz
CU+=48*de*J[2]*(a-z)*(a-x)*b*(b-z)*x*Wbz
CU-=de**2*J[2]*(a-z)**2*(a-x)*b*z*(a-b)*(b-z)*lam*(lam-2*x)**3
print('center',CU.deg(),flush=True)
eco=[1]
for v in (x,x,a,b):eco=mul(eco,[1,-v])
q=[0]*5
for j in range(2,7):
    v=[(720//factorial(j))*eco[6-j]]
    for i in range(2,j):v=mul(v,[i,z-x])
    for i,t in enumerate(v):q[i]+=t*lam**(j-2-i)
q0,q1,q2,q3,q4=q
w=lam-z;h=lam*q1-w*q0;d=lam**2*q2-w*h
l=h-w*q0;k=lam**3*q3-w*d
GL=3600*(z-x)**2*q0*k*Wab*Wbz+lam**2*de**2*J[2]*J[3]*q4*l*z*b*(z-a)**2*(a-x)*(b-x)
print('lead',GL.deg(),flush=True)
early_p=p

def divrem(a,b):
    assert len(b)
    if len(a)<len(b):return zero,a
    if len(b)==1:return sp(pow(int(b[0]),-1,MOD),a),zero
    a=a.copy()
    q=np.zeros(len(a)-len(b)+1,dtype='int64')
    v=pow(int(b[-1]),-1,MOD)
    for i in range(len(q)-1,-1,-1):
        t=(int(a[i+len(b)-1])*v)%MOD
        if t:
            q[i]=t
            a[i:i+len(b)]=(a[i:i+len(b)]-t*b)%MOD
    return trim(q), trim(a[:len(b)-1])
def div(a,b):
    q,r=divrem(a,b)
    assert not len(r)
    return q
def gcd(a,b):
    while len(b):
        a,b=b,divrem(a,b)[1]
    return sp(pow(int(a[-1]),-1,MOD),a) if len(a) else zero
def content(v):
    from functools import reduce
    return reduce(gcd,v,zero)
def det(M):
    n=len(M);g=one;sign=1
    for k in range(n-1):
        i=next((i for i in range(k,n) if len(M[i][k])),None)
        if i is None:return zero
        if i!=k:M[i],M[k]=M[k],M[i];sign=-sign
        piv=M[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                v=npoly(mp(piv,M[i][j]),mp(M[i][k],M[k][j]))
                M[i][j]=div(v,g)
        g=piv
    return sp(sign,M[-1][-1])
from functools import reduce
def project(C,name):
    c1=content(C.a+C.b)
    print(name,'content1 degree',len(c1)-1,flush=True)
    C=Biv(tuple(div(c,c1) for c in C.a),tuple(div(c,c1) for c in C.b))
    N=C.norm()
    c2=content(N); N=tuple(div(n,c2) for n in N)
    print(name,'content2 degree',len(c2)-1,'primitive norm degs', [len(v)-1 for v in N],flush=True)
    columns=[azm(N,tuple(one if i==j else zero for i in range(6))) for j in range(6)]
    rows=list(map(list,zip(*columns)))
    q=det(rows)
    print(name,'projection degree',len(q)-1,flush=True)
    return [c1,c2,q]
Cproj=project(CU,'center')
Lproj=project(GL,'lead')
cop=[]
for p in Cproj:
    for q in Lproj:
        g=gcd(p,q)
        if len(g)>1:cop.append(g)
print('projected pair gcd degrees',[len(q)-1 for q in cop],flush=True)
def spoly(a):
    return s.Poly.from_list(list(map(int,a[::-1])),sx,modulus=MOD)
fs={}
for q in cop:
    for f,e in spoly(q).factor_list()[1]:
        fs[f.monic().as_expr()]=f.monic()
assert len(fs)==30 and sum(f.degree() for f in fs.values())==138
assert all(f.is_irreducible for f in fs.values())
print('x-factor degrees', sorted(f.degree() for f in fs.values()),flush=True)

from collections import Counter
from sympy.polys.agca.extensions import FiniteExtension

def residue(F):
    pol=np.array(list(map(lambda t:int(t)%MOD,reversed(F.all_coeffs()))),dtype='int64')
    n=len(pol)-1
    assert pol[-1]==1
    if n==1:
        r=int(-pol[0])%MOD
    # Precomputed exact reductions x^j modulo the monic irreducible.
    N=max(2*n,max(len(q) for P in [CU,GL,lam,early_p,q0,l,k,*J,*cs]
              for q in P.a+P.b),max(len(q) for q in rels+list(alpha)+list(beta)))
    xt=np.zeros((n,N),dtype='int64');xt[0,0]=1
    for j in range(1,N):
        xt[1:,j]=xt[:-1,j-1]
        xt[:,j]=(xt[:,j]-xt[-1,j-1]*pol[:-1])%MOD
    class Fq:
        def __init__(self,a):
            if isinstance(a,np.ndarray):self.v=a
            else:
                self.v=np.zeros(n,dtype='int64');self.v[0]=int(a)%MOD
        @staticmethod
        def cv(a):return a if type(a) is Fq else Fq(a)
        def __bool__(a):return bool(a.v.any())
        def __add__(a,b):return Fq((a.v+Fq.cv(b).v)%MOD)
        __radd__=__add__
        def __neg__(a):return Fq((-a.v)%MOD)
        def __sub__(a,b):return Fq((a.v-Fq.cv(b).v)%MOD)
        def __rsub__(a,b):return Fq((Fq.cv(b).v-a.v)%MOD)
        def __mul__(a,b):return Fq((xt[:,:2*n-1] @ (np.convolve(a.v,Fq.cv(b).v)%MOD))%MOD)
        __rmul__=__mul__
        def inv(a):
            d=trim(a.v)
            assert len(d)
            g0,g1=pol,d;w0,w1=zero,one
            while len(g1):
                q,r=divrem(g0,g1);g0,g1=g1,r
                w0,w1=w1,npoly(w0,mp(q,w1))
            assert len(g0)==1
            w=sp(pow(int(g0[0]),-1,MOD),w0)
            return Fq((xt[:,:len(w)]@w)%MOD)
        def __truediv__(a,b):return a*Fq.cv(b).inv()
    def ev(a):return Fq((xt[:,:len(a)] @ a)%MOD)
    return Fq(0),Fq(1),ev(xp),ev,lambda a:tuple(ev(q) for q in a)
def saturation(F):
    K0,K1,t,val,za=residue(F)
    if not val(r) or any(not q for q in (t,t-1,2*t-1,3*t-2,4*t-3)):return 'scalar-guard',0
    relation=[val(q) for q in rels]
    aa,bb=za(alpha),za(beta)
    z0=(K0,)*6; z1=(K1,)+(K0,)*5
    def zp(a,b):return tuple(x+y for x,y in zip(a,b))
    def zn(a):return tuple(-q for q in a)
    def zm(a,b):
        w=[K0]*11
        for i,u in enumerate(a):
            if u:
                for j,v in enumerate(b):
                    if v:w[i+j]+=u*v
        for i in range(10,5,-1):
            if w[i]:
                for j,r in enumerate(relation):w[i-6+j]+=w[i]*r
        return tuple(w[:6])
    def bm(a,b):
        v=zm(a[1],b[1])
        return zp(zm(a[0],b[0]),zn(zm(bb,v))),zp(zp(zm(a[0],b[1]),zm(a[1],b[0])),zm(aa,v))
    def conv(P):return (za(P.a),za(P.b))
    basis=[]
    for j in range(12):
        a=tuple(K1 if i==j else K0 for i in range(12))
        basis.append((a[:6],a[6:]))
    piv={}
    def rowred(v):
        v=list(v[0]+v[1])
        for j,p in sorted(piv.items()):
            if v[j]:
                a=v[j];v=[q-a*d for q,d in zip(v,p)]
        return v
    for term in (CU,GL):
        t0=conv(term)
        for b in basis:
            v=rowred(bm(t0,b))
            for i,q in enumerate(v):
                if q:
                    piv[i]=[u/q for u in v]
                    break
            if len(piv)==12:return 'ideal-unit',12
    guard=(z1,z0)
    terms=[lam,early_p,q0,l,k,*J]
    terms.extend(cs[i]-cs[j] for i in range(5) for j in range(i))
    terms.extend(lam-q for q in cs)
    for q in terms:guard=bm(guard,conv(q))
    pp=guard
    for _ in range(3): pp=bm(pp,pp)
    p12=bm(pp,bm(bm(guard,guard),bm(guard,guard)))
    if not any(rowred(p12)):return 'guard-saturated',len(piv)
    return 'REGULAR SURVIVOR',len(piv)
verify=Counter()
for f in sorted(fs.values(),key=lambda f:f.degree()):
    tag,rank=saturation(f)
    verify[tag]+=1
    print('fiber',f.degree(),tag,rank,flush=True)
    if tag=='REGULAR SURVIVOR':print('survivor',f.as_expr(),rank,flush=True)
print('modular saturated check',MOD,verify,flush=True)

assert verify==Counter({'guard-saturated':24,'scalar-guard':6})
