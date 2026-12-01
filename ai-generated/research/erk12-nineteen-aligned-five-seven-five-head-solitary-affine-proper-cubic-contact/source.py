"""Proper affine cubic contact: exact characteristic-zero polynomial construction."""
import sys
from pathlib import Path
from flint import fmpq_poly

sys.dont_write_bytecode=True
prior=Path(__file__).resolve().parents[1]/'erk12-nineteen-aligned-five-seven-five-head-solitary-affine-active5-deficient-eight-donor'
sys.path.insert(0,str(prior))
from exact_poly import PP as B, F as RELF

def quo(a,z):
    q=[a[-1]]
    for c in reversed(a[1:-1]):q.append(c+z*q[-1])
    assert not (a[0]+z*q[-1])
    return q[::-1]
def ev(a,x):
    y=0
    for z in a[::-1]:y=y*x+z
    return y
def mul(F,G):
    Z=[0]*(len(F)+len(G)-1)
    for i,a in enumerate(F):
        for j,b in enumerate(G):Z[i+j]=Z[i+j]+a*b
    return Z
def add(F,G,sgn=1):
    Z=[0]*max(len(F),len(G))
    for i,a in enumerate(F):Z[i]=Z[i]+a
    for j,b in enumerate(G):Z[j]=Z[j]+sgn*b
    return Z
def hom(f,a,b):return sum(e*a**i*b**(len(f)-1-i) for i,e in enumerate(f))
def det(A):
    if len(A)==1:return A[0][0]
    v=0
    for j,a in enumerate(A[0]):
        if a:v=v+(-1)**j*a*det([r[:j]+r[j+1:] for r in A[1:]])
    return v

def residue_data(t,h,H):
    p,U=2*t,t**3; Hp,Ht=ev(H,p),ev(H,t)
    W=[20*t*t,-15*t,3*t**0]; R=[h-p,t**0]
    S=1000*t**4+360*H[3]*t**3+120*H[2]*t*t+36*H[1]*t+9*H[0]
    T=2400*t**4+800*H[3]*t**3+240*H[2]*t*t+60*H[1]*t+9*H[0]
    k=t*T
    Cp=Hp+t*ev([i*a for i,a in enumerate(H) if i],p)
    C=t*Hp-h*Cp
    G=quo(add([4*U*h*a for a in H],[Hp*a for a in mul(mul(R,[0,t**0]),W)],-1),p)
    J=quo(add([Hp*a for a in G],[4*t*t*C*a for a in H]),p)
    assert ev(G,p)==-4*t*t*C
    B=hom(J,k,S)
    Z=-hom(G,k,S)
    a=Hp*Z; d=p*B-a
    D4=add([U*(h-t)*u for u in H],[Ht*u for u in mul(R,[0,0,p,-t**0])],-1)
    D3=quo(D4,t)
    eq=hom(D3,d,B)
    ds=mul([-t,t**0],[sum(D3[i+j+1]*d**j*B**(2-j)
            for j in range(3-i)) for i in range(3)])
    # q is S² times the divided contact numerator; pair remainder cubic.
    q=[0,0,0]
    for i in range(4):
        for j in range(i):
            a0=G[i]*J[j]-G[j]*J[i]
            for l in range(i-j):
                q[i-1-l]=q[i-1-l]+a0*k**(j+l)*S**(2-j-l)
    assert add(mul([-k,S],q),add([B*a for a in G],[Z*a for a in J]),-1)==[0]*4
    lam=[a*t*Hp*h-p*(a*C+B*h*t*Hp),a*C+B*h*t*Hp]
    def rem(F,G):
       Z=list(F)+[0]*max(0,len(G)-1-len(F)); e=len(G)-1
       for i in range(len(Z)-1,e-1,-1):
          b=Z[i]/G[-1]
          for j,g in enumerate(G[:e]):Z[i-e+j]=Z[i-e+j]-b*g
       return Z[:e]
    prim=[0]+[a/(j+1) for j,a in enumerate(mul([0,-p,t**0],ds))]
    prim4=prim[2:]
    qt=mul([p*p,-2*p,t**0],q)
    om=det([rem(a,[0]+W) for a in [qt,[0]+qt,mul(prim4,lam)]])
    qh=hom(q,d,B)
    rb=h*B-a
    line=[rb*q[0],q[1]*d+q[0]*B-q[2]*d*(h-p)]
    H5=[0,0,0,-4*t*t/3,t,-t**0/5]
    KK=[0,0,0,0,-t*t/3,t/5,-t**0/30]
    K=[qh*a for a in prim]
    A=add(K,[B**3*Ht*a for a in mul(line,H5)])
    se=det([rem(a,H) for a in [A,[0]+A,KK,[0]+KK]])
    assert add(mul([hp*qh for hp in R],[0,t**0]),
               mul([-d,B],line),-1)==[d*rb*r for r in q]
    return locals()

zero,one=B(0),B(1)
t=B.gen()
def constant(v):
    return B.new(fmpq_poly([a]) for a in v)
def field_inverse(c):
    assert c.degree()==0
    x=fmpq_poly([a[0] for a in c.v])
    if x.degree()==0:return B(1/x[0])
    y,a,b=x.xgcd(RELF); assert y.degree()==0
    a=a/y[0]
    return constant([a[i] for i in range(len(c.v))])
def field_lc(x):
    return constant([a[x.degree()] for a in x.v])
def tdiv(x,y):
    if not x:return zero,zero
    if x.degree()<y.degree():return zero,x
    unit=field_inverse(field_lc(y))
    ym=y*unit
    q=x//ym
    return q*unit, x-q*ym
def texact(x,y):
    q,r=tdiv(x,y)
    assert not r and q*y==x
    return q
def trem(x,y):return tdiv(x,y)[1]
class HP:
    def __init__(self,a=()):
        if isinstance(a,(int,B)): self.v=[a if isinstance(a,B) else B(a)]
        else:self.v=list(a)
        while self.v and not self.v[-1]:self.v.pop()
    def to(self,z):
        return z if isinstance(z,HP) else HP(z)
    def __neg__(self):return HP(-v for v in self.v)
    def __bool__(self):return bool(self.v)
    def __eq__(self,o):return self.v==self.to(o).v
    def __add__(self,o):
        o=self.to(o); return HP(self[i]+o[i] for i in range(max(len(self.v),len(o.v))))
    __radd__=__add__
    def __sub__(self,o):return self+(-self.to(o))
    def __rsub__(self,o):return self.to(o)+(-self)
    def __getitem__(self,j):return self.v[j] if j<len(self.v) else zero
    def __mul__(self,o):
        o=self.to(o)
        if not self or not o:return HP()
        u=[zero]*(len(self.v)+len(o.v)-1)
        for j,a in enumerate(self.v):
            for i,b in enumerate(o.v):u[j+i]=u[j+i]+a*b
        return HP(u)
    __rmul__=__mul__
    def __truediv__(self,k):
        if isinstance(k,HP):
            assert k.v in ([B(3)], [B(1)])
            k=3 if k.v==[B(3)] else 1
        return HP(a/k for a in self.v)
    def __pow__(self,k):
        if k==0:return HP(1)
        y,z=HP(1),self
        while k:
            if k&1:y=y*z
            k>>=1
            if k:z=z*z
        return y
    def degrees(self):return max(a.degree() for a in self.v),len(self.v)-1
    def eval(self,c):
        y=zero
        for a in reversed(self.v):y=y*c+a
        return y
    def divscalar(self,s):return HP(texact(a,s) for a in self.v)

def univ(a):
    assert isinstance(a,HP) and len(a.v)<=1
    return a[0]
def quotient(a, z):
    q=[a[-1]]
    for c in reversed(a[1:-1]): q.append(c+z*q[-1])
    assert a[0]+z*q[-1]==0
    return q[::-1]

class MonicAlgebra:
    """Polynomial coefficient monic root algebra in the scaled h variable."""
    def __init__(self,f):
        assert f[-1]==one
        self.f=f[:-1];self.n=len(self.f)
    def mult(self,a,b):
        d=self.n; c=[zero]*(2*d-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):c[i+j]+=x*y
        for i in range(2*d-2,d-1,-1):
            for j,g in enumerate(self.f):c[i-d+j]-=c[i]*g
        return c[:d]
    def plus(self,a,b):return [a+b for a,b in zip(a,b)]
    def c(self,a):return [a]+[zero]*(self.n-1)
    def basis(self,i):return [one if k==i else zero for k in range(self.n)]
    def norm(self,a):
        return det([self.mult(a,self.basis(i)) for i in range(self.n)])
    def ev(self,coeff):
        r=self.c(zero)
        z=self.basis(1)
        for a in reversed(coeff):r=self.plus(self.mult(r,z), self.c(a))
        return r

def res(a,b):
    n,m=len(a.v)-1,len(b.v)-1
    u=a[n]; assert u
    us=[one]
    for k in range(max(n,m)*(max(n,m)+1)):
        us.append(us[-1]*u)
        if k+1>=max(m,n-1,(n-1)*m):break
    F=MonicAlgebra([a[k]*us[n-k-1] for k in range(n)]+[one])
    g=F.ev([b[j]*us[m-j] for j in range(m+1)])
    vv=F.norm(g)
    return texact(vv, us[(n-1)*m])

def linres(a,b):return a[1]*b[0]-a[0]*b[1]

def source():
    hi,h=HP(t), HP([zero,one])
    Xi=B.xi()
    kw=[HP(a) for a in quotient([B(c)/132 for c in [-1,20,-120,300,-330,132]],Xi)]
    L=residue_data(hi,h,kw)
    S,T=(univ(L[i]) for i in ['S','T'])
    Hp,Ht=(univ(L[i]) for i in ['Hp','Ht'])
    b,z=L['B'],L['Z']
    M=3*T*T-15*T*S+20*S*S
    f=L['eq'].divscalar(t**6*Hp*M**3)
    o=L['om'].divscalar(t**16*Hp**4*M**5)
    g=L['se'].divscalar(t**22*Hp**2*M**10)
    assert [a.degrees() for a in (f,o,g)]==[(39,4),(59,9),(134,14)]
    b,z=[v.divscalar(t*t*M) for v in (b,z)]
    fct=[t,Hp,Ht,texact(linres(b,z),Hp),linres(b,L['D4'][-1]),texact(2*t*b.eval(t)-Hp*z.eval(t),t)]
    assert [L[k].degrees() for k in ('eq','om','se')]==[(73,4),(131,9),(244,14)]
    assert [v.degree() for v in fct]==[1,4,4,16,15,12]
    return L,f,o,g,fct
