"""Exact arithmetic for the physical sixth carrier, in two independent modes."""
# Inputs are the genuine fifth-zero/y-tap actual scalar chart.
from sys import argv
from os import environ
direct=len(argv)>1 and argv[1]=='direct'
if direct:environ["SYMPY_GROUND_TYPES"]="python"
import sympy as s
from flint import fmpz_mpoly_ctx as ctx, fmpz_poly
B=ctx.get(("x","w"),"lex")
xx,ww=B.gens()
one=B.constant(1)
def ex(a,b):
    q,r=divmod(a,b)
    assert r.is_zero()
    return q
class Q:
    def __init__(self,a=0,b=None):
        if isinstance(a,Q):
            self.a,self.b=a.a,a.b
            return
        self.a=B.constant(a) if isinstance(a,int) else a
        self.b=one if b is None else b
        assert not self.b.is_zero()
        if self.a.is_zero():
            self.b=one
        elif self.b!=one:
            u=self.a.gcd(self.b)
            self.a,self.b=ex(self.a,u),ex(self.b,u)
    def __bool__(self):return not self.a.is_zero()
    def __add__(self,v):
        v=Q(v)
        d=self.b.gcd(v.b); a,b=ex(self.b,d),ex(v.b,d)
        return Q(self.a*b+v.a*a,self.b*b)
    __radd__=__add__
    def __neg__(self):return Q(-self.a,self.b)
    def __sub__(self,v):return self+-Q(v)
    def __rsub__(self,v):return Q(v)+-self
    def __mul__(self,v):
        v=Q(v)
        if not self or not v:return Q(0)
        d=self.a.gcd(v.b); e=self.b.gcd(v.a)
        return Q(ex(self.a,d)*ex(v.a,e),ex(self.b,e)*ex(v.b,d))
    __rmul__=__mul__
    def __truediv__(self,v):
        v=Q(v); assert v
        return self*Q(v.b,v.a)
    def __rtruediv__(self,v):return Q(v)/self
    def __pow__(self,n):return Q(self.a**n,self.b**n)

x,w=Q(xx),Q(ww)
def trim(a):
    while len(a)>1 and not a[-1]:a.pop()
    return a
def add(a,b):
    return trim([(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0)
         for i in range(max(len(a),len(b)))])
def sc(a,k):return trim([v*k for v in a])
def su(a,b):return add(a,sc(b,-1))
def mul(a,b):
    c=[Q() for _ in range(len(a)+len(b)-1)]
    for i,v in enumerate(a):
        for j,r in enumerate(b):c[i+j]+=v*r
    return trim(c)
def I(a):return [Q()]+[v/(i+1) for i,v in enumerate(a)]
def E(a,b):
    d=Q()
    for c in reversed(a):d=d*b+c
    return d
def sn(s):return [-Q(s),Q(1)]
def hull(ss):
    h=[Q(1)]
    for s in ss:h=mul(h,sn(s))
    return h
def quo(a,b):
    h=a[:]; q=[Q() for _ in range(max(1,len(a)-len(b)+1))]
    for j in range(len(a)-len(b),-1,-1):
        v=h[j+len(b)-1]; q[j]=v
        for i,c in enumerate(b):h[i+j]-=v*c
    assert not any(h)
    return trim(q)
def ip(ss,vs):
    h=[Q()]
    for i,(s,b) in enumerate(zip(ss,vs)):
        if direct:
            r=hull(ss[:i]); h=add(h,sc(r,(b-E(h,s))/E(r,s)))
        else:
            r=hull(ss[:i]+ss[i+1:]); h=add(h,sc(r,b/E(r,s)))
    return h
C=ctx.get(("z","w","x"),"lex")
Z,W,A=C.gens()
def mp(u,j=0):return C.from_dict({(j,b,a):int(v) for (a,b),v in u.to_dict().items()})
def cle(H):
    d=one
    for a in H:d=ex(d,d.gcd(a.b))*a.b
    return sum(mp(a.a*ex(d,a.b),i) for i,a in enumerate(H)),mp(d)
def sat(r,g):
    while not r.is_zero():
        s=r.gcd(g)
        if not s.total_degree():break
        r=ex(r,s)
    return r
def pro(f,g,i):
    r=f.resultant(g,i)
    print("pro",i, tuple(map(int,r.degrees())),flush=True)
    return r
def wu(p):
    out=[0]*(p.degrees()[2]+1)
    for (i,j,k),c in p.to_dict().items():
        assert i==j==0
        out[k]=int(c)
    return fmpz_poly(out)

q2=x*x-4*x+1; m=(x-2)*(2*x-1); d0=5*x*x-14*x+5
y=-x*(x+1)/q2; mu=q2/(10*m); a0=-x*(x+1)/(5*m)-y; k=6*(x-1)**2/(5*m)
slope=1-(1+w)*(k+mu/w)
u=(y+(1+w)*a0)/slope; v=u+w*(u-y)
p3=hull((0,1,x));p4=mul(p3,sn(y));p5=mul(p4,sn(u));p6=mul(p5,sn(v))
L=I(p3); N=w*E(p4,u)-E(L,u); H=u-y-a0-k*v
S=mu*v*E(p4,v)/H
Bv=-(1+w)*N*S/(u*(u-x)*(v-1)*(v-y))
F=(1+w)*mu*N*(v-x)/(u*(u-x))+mu*(v-1)*(v-x)*(v-y)-H*E(L,v)/(v*v)
if direct:
    F=(S-E(L,v)-Bv)*H/v**2
F=ex(mp(F.a),W*W*A*A*(A+1))
assert F.degrees()==(0,8,14)

ss=(Q(1),y,u,v); Bs=(-E(L,ss[0]),-E(L,y),N,Bv)
X=hull((0,)); X2=mul(X,X); X3=mul(X,X2); X4=mul(X2,X2)
Sh=hull((Q(),Q(1),y))
if direct:
    zu=w*E(p4,u)/E(Sh,u)
    zv=S/E(Sh,v)
    kR=(zv-zu)/(v-u)
    R1=[zu-u*kR,kR]
else:
    R1=ip((u,v),(w*(u-x),mu*v*(v-x)/H))
f=su(mul(Sh,R1),L)
P=hull((Q(0),)+ss); IP=I(P); I2P=I(IP)
I2f=I(I(f)); I3f=I(I2f)

def zcoef(f,j):
    return C.from_dict({(0,int(b),int(a)):c for (i,b,a),c in f.to_dict().items() if int(i)==j})
def zbareiss(f,g):
    m,n=int(f.degrees()[0]),int(g.degrees()[0])
    u=[zcoef(f,j) for j in range(m,-1,-1)]
    v=[zcoef(g,j) for j in range(n,-1,-1)]
    O=C.constant(0)
    M=[[O]*i+u+[O]*(n-1-i) for i in range(n)]
    M.extend([O]*i+v+[O]*(m-1-i) for i in range(m))
    den=C.constant(1);sgn=1;d=m+n
    for k in range(d-1):
        j=next((j for j in range(k,d) if not M[j][k].is_zero()),None)
        if j is None:return O
        if j!=k:
            M[j],M[k]=M[k],M[j]
            sgn=-sgn
        lead=M[k][k]
        for i in range(k+1,d):
            tap=M[i][k]
            for j in range(k+1,d):
                M[i][j]=ex(lead*M[i][j]-tap*M[k][j],den)
            M[i][k]=O
        den=lead
    return sgn*M[-1][-1]
def sparse_rows(F):
    n=int(F.degrees()[1])
    d=int(F.degrees()[2])
    out=[[0]*(d+1) for _ in range(n+1)]
    for (i,j,k),c in F.to_dict().items():
        assert not i
        out[n-int(j)][int(k)]=int(c)
    return [fmpz_poly(a) for a in out]

def projection():
    T=3*(A-1)**2*W-(7*A*A-19*A+7)
    G=A*(A-1)*(A+1)*(A-2)*(2*A-1)*W*(W+1)
    for b in (q2,d0,N,H,u,u-1,u-x,u-y,v,v-1,v-x,v-y,v-u,Bv,slope):
        G*=mp(b.a)*mp(b.b)
    def mult(g):
        h=I(g)
        return ip(ss,[-E(h,a)/b for a,b in zip(ss,Bs)])
    if direct:
        src=hull(ss)
        t=Q()
        for i,(a,b) in enumerate(zip(ss,Bs)):
            t+=E(IP,a)/(b*E(hull(ss[:i]+ss[i+1:]),a))
        Vp=add(ip(ss,[E(I2P,a)/b for a,b in zip(ss,Bs)]),sc(src,t))
    else:
        tau=ip(ss,[E(IP,a)/b for a,b in zip(ss,Bs)])
        Vp=add(mult(p6),mul(sn(x),tau))
    jp=quo(I2P,X3)
    vp_small=su(Vp,sc(jp,42*(Vp[4] if len(Vp)>4 else Q())))
    kf=quo(I3f,X4)
    assert len(jp)==5 and len(vp_small)<=4 and len(kf)<=4
    PP,dP=cle(jp)
    HH,dH=cle(vp_small)
    JJ,dJ=cle(kf)
    G*=dP*dH*dJ*T

    K0=zbareiss(PP,HH) if direct else PP.resultant(HH,0)
    r0=sat(K0,G)
    assert tuple(map(int,r0.degrees()))==(0,92,124)
    return F,r0

def unpack(f):
    return {(int(k),int(j)):int(c) for (i,j,k),c in f.to_dict().items() if not i}
