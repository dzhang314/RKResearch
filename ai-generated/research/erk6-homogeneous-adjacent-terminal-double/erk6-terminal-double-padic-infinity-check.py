
# Run after the V5 symbolic prefix through its definition of R.
# No determinant enumeration, numerical roots, or p-adic precision defaults.
RE=R
top=s.Poly(RE,sx).nth(11)
assert s.expand(top-135000*(5*sz-3)*(17*sz-12)*(12*sz**2-15*sz+4)**2)==0
assert s.Poly(top,sz,modulus=23).degree()==6 and int(top.subs(sz,0))%23
assert s.Poly(12*sz**2-15*sz+4,sz,modulus=23).is_irreducible
assert not s.rem(s.Poly(RE,sx).nth(10),12*sz**2-15*sz+4,sz)
def jetfield(N):
    Q=s.QQ
    class F:
        def __init__(self,v=0):
            self.v=tuple(v) if type(v) in (tuple,list) else (Q.convert(v),)+(Q.zero,)*(N-1)
        @staticmethod
        def c(a):return a if type(a) is F else F(a)
        def __add__(a,b):return F([u+v for u,v in zip(a.v,F.c(b).v)])
        __radd__=__add__
        def __neg__(a):return F([-u for u in a.v])
        def __sub__(a,b):return a+-F.c(b)
        def __rsub__(a,b):return F.c(b)+-a
        def __mul__(a,b):return F(mul(a.v,F.c(b).v)[:N])
        __rmul__=__mul__
        def __bool__(a):return any(a.v)
        def inv(a):
            assert a.v[0]
            y=[1/a.v[0]]
            for i in range(1,N):y.append(-sum(v*u for v,u in zip(a.v[1:i+1],reversed(y)))/a.v[0])
            return F(y)
        def __truediv__(a,b):return a*F.c(b).inv()
        def __rtruediv__(a,b):return F.c(b)*a.inv()
        def __pow__(a,n):
            u=F(1)
            for i in range(n):u=u*a
            return u
    return F,F([Q.zero,Q.one]+[Q.zero]*(N-2))

def rbar(z,t,N):
    C=s.Poly(RE,sx)
    out=0
    for i in range(N):
        A=s.Poly(C.nth(11-i),sz)
        out+=sum(q*z**k for (k,),q in A.terms())*t**i
    return out
def padic(q,p):
    if not q:return None
    n,d=map(int,s.sympify(q).as_numer_denom())
    v=0
    while n%p==0:n//=p;v+=1
    while d%p==0:d//=p;v-=1
    return v
F,t=jetfield(4)
Hl=s.Poly(RE,sx).nth(11)
for z0 in [s.Rational(3,5),s.Rational(12,17)]:
    slope=s.diff(Hl,sz).subs(sz,z0)
    assert padic(slope,23)==0
    z=F(z0)
    for j in range(1,4):
        a=rbar(z,t,j+1).v[j]
        z=z-F(a/slope)*t**j
    assert not rbar(z,t,4)
    a=(5-4*t)/(4-3*t);b=(65*t-78)/(15*(4-3*t))
    g=(5-4*t)/(5*(3-2*t));d=(35*t-42)/(30*(3-2*t))
    dn=z*z-a*z+g
    S=(z**3+b*z-d)/dn; V=g*S+d
    U,pr=quadratic(F.c,S-z,V/z)
    c=[U(0),U(0,1),U(S-z,-1),U(z)]
    assert padic(pr(c[i]-c[j] for i in range(4) for j in range(i)).norm().v[0],23)==0
    P=[pr(c[i]-y for j,y in enumerate(c) if j!=i)*(U(t)*c[i]-1) for i in range(4)]
    Jc=[sum(v/(j+1) for j,v in enumerate(mul(elementary(c[:i]+c[i+1:]),[-1,U(t)]))) for i in range(4)]
    m=[a/p for a,p in zip(Jc,P)]
    assert all(padic(v.norm().v[0],23)==0 for v in m[1:4])
    def f(i,j):
        delt=(c[i]-c[j])**2/(P[i]*P[j])
        return -(Jc[i]-Jc[j])**2/(2*P[i]*P[j]),delt,delt*(c[i]+c[j])
    A,B,C=f(0,1); UA=(m[1]*c[1]-A)/B
    D,E,H=map(sum,zip(f(0,2),f(1,2)))
    p=H-E*c[1]; h=m[2]*c[2]-D-E*UA
    assert padic(p.norm().v[0],23)==0
    def W(i,j):
        A,B,C=f(i,j);return A+B*(UA-c[1]*h/p)+C*h/p
    cube=sum(W(j,k)*W(i,j)/m[j]*(U(t)*c[i]-1)*(U(t)*c[j]-1)*(U(t)*c[k]-1)
       for k in range(4) for j in range(k) for i in range(j))-(U(t)/2-1)**3/6
    seen=False
    for n in range(4):
        a,b=cube.p.v[n],cube.q.v[n]
        if a or b:
            norm=a*a+(S-z).v[0]*a*b+(V/z).v[0]*b*b
            print('root',z0,'first nonzero degree',n,'coeff',a,b,'norm 23-value',padic(norm,23),flush=True)
            assert n==1 and padic(norm,23)==0
            seen=True
            break
    assert seen

Hp=s.Poly(RE,sx); Y=12*sz**2-15*sz+4
Q,y=liftfield(s.Poly(Y,sz,domain=s.QQ))
def ev(a):return sum(Q.convert(c)*y**i for (i,),c in s.Poly(a,sz,domain=s.QQ).terms())
a=ev(s.diff(Hp.nth(11),sz,2)/2)
b=ev(s.diff(Hp.nth(10),sz))
c=ev(Hp.nth(9))
def residue(t):return s.Poly(Q.to_sympy(t).subs(Q.ext.as_expr(),sz),sz,domain=s.QQ).as_expr()
def mod23(t):
    v=[]
    for q in t.to_list():
        n,d=map(int,s.sympify(Q.dom.to_sympy(q)).as_numer_denom());v.append(n*pow(d,-1,23)%23)
    return v

ee,prod0=quadratic(Q,-b/a,c/a)
Y=ee(y); U0=ee(0,1)
pp=s.Poly.from_list([a,b,c],s.Symbol("u"),domain=Q)
assert pp.is_irreducible

def valuation23(q):
    if not q:return 100
    n,d=map(int,Q.dom.to_sympy(q).as_numer_denom())
    v=0
    while n%23==0:n//=23;v+=1
    while d%23==0:d//=23;v-=1
    return v

def val23_b(q):
    if not q:return 100
    return min(valuation23(u) for u in q.to_list())
def val23_ee(q):
    return min(val23_b(q.p),val23_b(q.q))
def is_unit(q):
    return val23_ee(q)==0 and not val23_b(q.norm())
assert all(val23_b(k)==0 for k in (a,c,b*b-4*a*c))

from math import prod
N=12
class L:
    def __init__(self,v=0,lo=0,hi=N):
        vv=list(v) if type(v) in (tuple,list) else [ee.c(v)]
        assert lo<=hi
        vv=vv[:hi-lo]
        while vv and not vv[0]:
            vv.pop(0);lo+=1
        self.hi=hi
        self.lo=lo if vv else hi
        self.v=tuple(vv)
    @staticmethod
    def cv(a):return a if type(a) is L else L(a)
    def get(a,i):
        assert i<a.hi
        return a.v[i-a.lo] if a.lo<=i<a.lo+len(a.v) else ee(0)
    def __bool__(a):return bool(a.v)
    def __neg__(a):return L([-u for u in a.v],a.lo,a.hi)
    def __add__(a,b):
        b=L.cv(b);h=min(a.hi,b.hi);l=min(a.lo,b.lo,h)
        return L([a.get(i)+b.get(i) for i in range(l,h)],l,h)
    __radd__=__add__
    def __sub__(a,b):return a+-L.cv(b)
    def __rsub__(a,b):return L.cv(b)+-a
    def __mul__(a,b):
        b=L.cv(b);l=a.lo+b.lo;h=min(a.hi+b.lo,b.hi+a.lo)
        if not a or not b:return L([],h,h)
        return L(mul(a.v,b.v),l,h)
    __rmul__=__mul__
    def __pow__(a,n):
        r=L(1)
        for i in range(n):r=r*a
        return r
    def inv(a):
        assert a and is_unit(a.v[0]), ("nonunit division",a.lo,val23_b(a.v[0].norm()) if a else None)
        n=a.hi-a.lo;y=[1/a.v[0]]
        for i in range(1,n):y.append(-sum(a.get(a.lo+j)*y[i-j] for j in range(1,i+1))/a.v[0])
        return L(y,-a.lo,a.hi-2*a.lo)
    def __truediv__(a,b):return a*L.cv(b).inv()
    def __rtruediv__(a,b):return L.cv(b)*a.inv()
    def shift(a,k):return L(a.v,a.lo+k,a.hi+k)

t=L([ee(1)],1,N)
def Rbar(z,N0):
    P=s.Poly(RE,sx)
    return sum(sum(L(Q.convert(c))*z**j for (j,),c in s.Poly(P.nth(11-i),sz).terms())*t**i for i in range(N0))
# Hensel lift for y+t*u(t); the first two coefficients vanish identically in u.
slope0=2*ee(a)*U0+b
assert is_unit(slope0)
u=L(U0);z=L(Y)+t*u
for j in range(1,N-2):
    err=Rbar(z,j+3).get(j+2)
    u=u-L(err/slope0)*t**j
    z=L(Y)+t*u
u=L(u.v,u.lo,N-2)
z=L(Y)+t*u
assert Rbar(z,N-1).lo>=N-1
print('z infinity branch jets ready',flush=True)
aa=(5-4*t)/(4-3*t);bb=(65*t-78)/(15*(4-3*t))
g=(5-4*t)/(5*(3-2*t));d=(35*t-42)/(30*(3-2*t))
dl=z*z-aa*z+g
S=(z**3+bb*z-d)/dl;V=g*S+d
Ss=(S-z).shift(1); Ps=(V/z).shift(2)
sig=Ss.get(0)
assert is_unit(sig) and is_unit(sig-1)
small=L(0)
for j in range(1,min(Ss.hi,Ps.hi)):
    err=(small*small-Ss*small+Ps).get(j)
    small=small+L(err/sig)*t**j
small=L(small.v,small.lo,min(Ss.hi,Ps.hi))
large=Ss-small
short=small.shift(-1);wide=large.shift(-1); X=L([ee(1)],-1,N)
print('earlier clock vals', short.lo,wide.lo,flush=True)
for expect,(a,b) in enumerate([(short,wide),(wide,short)],6):
    print("orientation",a.lo,b.lo,flush=True)
    c=[L(0),a,b,z,X]
    m,p,h,W=pair_data(c,lambda a:prod(a))
    print('mass vals',*[mi.lo for mi in m],flush=True)
    R=prefix(c,L,m,p,W)
    res=sum(m[k]*R[k][j]*R[j][i]*(t*c[i]-1)*(t*c[j]-1)*(t*c[k]-1)
                for k in range(4) for j in range(k) for i in range(j))
    res=res-p*p*(t/2-1)**3/6
    print('C leading',res.lo,'known through',res.hi-1,'unit',bool(res and is_unit(res.v[0])), 'valnorm', val23_b(res.v[0].norm()) if res else None,flush=True)

    assert res and res.lo==expect and is_unit(res.v[0])

from sympy.polys.agca.extensions import FiniteExtension
r6=s.Poly(RE,sz).LC(); pR=s.Poly(r6,sx,modulus=23)
assert pR.gcd(pR.diff()).degree()==0
assert pR.gcd(s.Poly(sx*(sx-1)*(3*sx-2)*(4*sx-3),sx,modulus=23)).degree()==0
assert [(f.degree(),e) for f,e in pR.factor_list()[1]]==[(1,1),(4,1),(6,1)]
for f,e in pR.factor_list()[1]:
 K=FiniteExtension(f); x=K.generator
 A=(5*x-4)/(4*x-3); G=(5*x-4)/(5*(3*x-2))
 E,pr=quadratic(K,A,G)
 c=[E(0),E(0,1),E(A,-1),E(x)]
 Pi=[pr(u-v for j,v in enumerate(c) if i!=j) for i,u in enumerate(c)]
 assert all(P.norm() for P in Pi)
 J0=[J(c,i) for i in range(4)]
 m=[a/b for a,b in zip(J0,Pi)]
 def W(i,j):
    q=(c[i]-c[j])**2/(Pi[i]*Pi[j])
    return -(J0[i]-J0[j])**2/(2*Pi[i]*Pi[j]),q,q*(c[i]+c[j])
 A,B,C=W(0,1);U=(m[1]*c[1]-A)/B
 A,B,C=map(sum,zip(W(0,2),W(1,2)))
 p=C-B*c[1];h=m[2]*c[2]-A-B*U
 assert p.norm() and all(m[j].norm() for j in (1,2))
 Wa,Ba,Ca=W(1,2)
 Wab=Wa+Ba*U
 x0=E(x); aa,bb=c[1:3]
 limit=-aa*x0*(aa-x0)*(bb-x0)*Wab-(E(1)/2-x0)**3/6
 assert limit.norm()
 print('z-infinity limit norm',f.degree(),limit.norm(),flush=True)
