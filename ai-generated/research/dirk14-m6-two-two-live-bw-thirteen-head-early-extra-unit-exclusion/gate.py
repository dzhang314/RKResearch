"""Exact quadratic contact and independent residue-field primitive determinant tests."""
from fractions import Fraction
from math import isqrt
from sys import argv
mode=argv[1]
assert mode in ("fast","direct")
if mode=="fast":
    from flint import fmpz_mod_poly_ctx, fq_default_ctx

def trim(a):
    a=list(a)
    while a and a[-1]==0:a.pop()
    return a
def scale(a,s):return [c*s for c in a]
def add(a,b):
    z=[0]*max(len(a),len(b))
    for i,v in enumerate(a):z[i]+=v
    for i,v in enumerate(b):z[i]+=v
    return trim(z)
def mul(a,b):
    if not a or not b:return []
    z=[0]*(len(a)+len(b)-1)
    for i,v in enumerate(a):
        for j,w in enumerate(b):z[i+j]+=v*w
    return trim(z)
def ev(a,t):
    if mode=="direct":return sum(c*t**j for j,c in enumerate(a))
    out=0
    for c in reversed(a):out=out*t+c
    return out
def roots(K,*rs):
    out=[K(1)]
    for r in rs:out=mul(out,[-r,K(1)])
    return out
def I(K,a):return [K(0)]+[v/(i+1) for i,v in enumerate(a)]

class Fp:
    def __init__(self,val):
        z=Fraction(val);self.val=z.numerator*pow(z.denominator,-1,1361)%1361
    def __eq__(self,x):
        if isinstance(x,Pair):return NotImplemented
        y=x if isinstance(x,Fp) else Fp(x)
        return self.val==y.val
    def __add__(self,x):
        if isinstance(x,Pair):return NotImplemented
        y=x if isinstance(x,Fp) else Fp(x)
        return Fp(self.val+y.val)
    __radd__=__add__
    def __neg__(self):return Fp(-self.val)
    def __sub__(self,x):return self+(-x)
    def __rsub__(self,x):return -self+x
    def __mul__(self,x):
        if isinstance(x,Pair):return NotImplemented
        y=x if isinstance(x,Fp) else Fp(x)
        return Fp(self.val*y.val)
    __rmul__=__mul__
    def __truediv__(self,x):
        if isinstance(x,Pair):return NotImplemented
        y=x if isinstance(x,Fp) else Fp(x)
        return Fp(self.val*pow(y.val,-1,1361))
    def __rtruediv__(self,x):return Fp(x)/self
    def __pow__(self,n):return Fp(pow(self.val,n,1361))

class Ext:
    """Quadratic extension with generator square = lin*generator + const."""
    def __init__(self,K,lin,const):
        self.K=K;self.lin=K(lin);self.const=K(const)
    def __call__(self,a,b=0):
        return a if isinstance(a,Pair) else Pair(self,a,b)
    def gen(self):return self(0,1)

class Pair:
    def __init__(self,F,a,b):
        self.F=F;self.a=F.K(a) if not isinstance(a,F.K) else a;self.b=F.K(b) if not isinstance(b,F.K) else b
    def __eq__(self,x):
        y=self.F(x);return self.a==y.a and self.b==y.b
    def __add__(self,x):
        y=self.F(x);return self.F(self.a+y.a,self.b+y.b)
    __radd__=__add__
    def __neg__(self):return self.F(-self.a,-self.b)
    def __sub__(self,x):return self+(-self.F(x))
    def __rsub__(self,x):return -self+x
    def __mul__(self,x):
        y=self.F(x);q=self.b*y.b
        return self.F(self.a*y.a+q*self.F.const,self.a*y.b+self.b*y.a+q*self.F.lin)
    __rmul__=__mul__
    def __truediv__(self,x):
        y=self.F(x); c=self.F(y.a+y.b*self.F.lin,-y.b)
        z=y*c;assert z.b==0 and z.a!=0
        out=self*c
        return self.F(out.a/z.a,out.b/z.a)
    def __rtruediv__(self,x):return self.F(x)/self
    def __pow__(self,n):
        if n==0:return self.F(1)
        r=self**(n//2);return r*r*self if n%2 else r*r

def fourth(K,x,j):
    if j==2:return [405*x-180,-385*x,30*x+155]
    return [39*x,-33*(x+1),K(29)]

# The exact characteristic-zero factor, not a modular assertion.
K=Ext(Fraction,Fraction(7,3),-1);x=K.gen(); y=3*(x+1)/5
o,n=K(0),K(1);p3=roots(K,o,n,x);p4=roots(K,o,n,x,y)
varphi=I(K,p3);Psi=I(K,varphi)
a0=ev(Psi,n)/ev(varphi,n)
s=(ev(Psi,x)/ev(varphi,x)-a0)/(x-1)
ell=[a0-s,s]
assert ell==[-y,K(Fraction(11,5))]
eps=K(Fraction(1,20))-s/4
assert eps==K(Fraction(-1,2))
for j in (2,3):
    a=y if j==2 else x
    B=scale(roots(K,n,a),-y*y/a)
    E=add(scale(mul(roots(K,-y,y,o),p4),eps),mul(B,I(K,p4)))
    target=scale(mul(roots(K,o,o,o,n,a),fourth(K,x,j)),K(Fraction(-1 if j==2 else -7,250)))
    if mode=="fast":
        assert E==target
    else:
        assert len(E)<=8 and len(target)<=8
        assert all(ev(E,K(q))==ev(target,K(q)) for q in range(8))
print("Both exact characteristic-zero KH factors give the same quadratic for the real fourth and fifth.")

def interp(K,z,a):
    assert all(s!=t for i,s in enumerate(z) for t in z[i+1:])
    out=[]
    if mode=="fast":
        for i,s in enumerate(z):
            q=roots(K,*(r for j,r in enumerate(z) if j!=i))
            out=add(out,scale(q,a[i]/ev(q,s)))
    else:
        basis=[K(1)]
        for s,v in zip(z,a,strict=True):
            out=add(out,scale(basis,(v-ev(out,s))/ev(basis,s)))
            basis=mul(basis,[-s,K(1)])
    assert all(ev(out,s)==v for s,v in zip(z,a,strict=True))
    return out

p=1361
assert all(p%i for i in range(2,isqrt(p)+1))
assert mul([-671,1],[-1146,1]) and [(3*c)%p for c in mul([-671,1],[-1146,1])]==[3,p-7,3]
fs={(2,671):[[790,1202,1]],(2,1146):[[1310,656,1]],
    (3,671):[[1016,1],[472,1]],(3,1146):[[595,1],[681,1]]}
expect={ (2,671,790):(1126,585), (2,1146,1310):(1165,697),
         (3,671,1016):(833,), (3,671,472):(507,), (3,1146,595):(379,), (3,1146,681):(467,) }
totals={2:0,3:0}
for (j,x0),factors in fs.items():
    Z=Fp;x0=Z(x0)
    q0=fourth(Z,x0,j)
    assert q0[-1]!=0
    m=[Z(1)]
    for f in factors:m=mul(m,list(map(Z,f)))
    assert scale(m,q0[-1])==q0
    for f in factors:
        if len(f)==3:
            disc=Fp(f[1]**2-4*f[0])
            assert disc!=0 and disc**((p-1)//2)==-1
        if mode=="fast":
            K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(f))
            u=K.gen()
        elif len(f)==2:
            K=Fp;u=K(-f[0])
        else:
            K=Ext(Fp,-f[1],-f[0]);u=K.gen()
        z=int(x0.val);x=K(z)
        q=fourth(K,x,j)
        y=3*(x+1)/5; a=y if j==2 else x
        v=-q[1]/q[2]-u
        assert ev(q,u)==ev(q,v)==0
        o,n=K(0),K(1)
        assert all(r!=s for i,r in enumerate([o,n,x,y,u,v]) for s in [o,n,x,y,u,v][i+1:])
        p3=roots(K,o,n,x);p4=roots(K,o,n,x,y);p5=roots(K,o,n,x,y,u)
        F=I(K,p3);J=I(K,p4);K4=I(K,[o]+p4)
        J5=I(K,p5);K5=I(K,[o]+p5)
        k=6*(x-1)**2/(5*(x-2)*(2*x-1))
        hu=ev(J,u)/(k*u)
        assert hu!=0
        psi=interp(K,[o,n,a],[o,ev(K4,n)/ev(F,n),ev(K4,a)/ev(F,a)])
        chi2=add(psi,[o,-u*k])
        chi3=interp(K,[o,n,a,u],[o,ev(K5,n)/ev(F,n),ev(K5,a)/ev(F,a),ev(K5,u)/hu])
        E=ev(chi2,v)*ev(K5,v)-ev(chi3,v)*ev(J5,v)
        assert E!=0
        es=expect[j,z,f[0]]
        want=K(es[0]) if len(es)==1 else K(es[0])+es[1]*u
        assert E==want
        totals[j]+=len(f)-1
assert totals=={2:4,3:4}
print("At prime 1361, all eight geometric earlier-clock places have a nonzero genuine fifth determinant at the other unit-quadratic root.")
