PINS=[["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-zero-scale-quadratic-physical-tenth-residue-two","9b5809390be8eebf1742cc476e10b4e4fa068605105057480da8700cd4285c80"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-zero-scale-geometric-census-first-quadratic-jet","17fdab38b1c6ac26803f33fd68ed47f3f1580298c9f2a4d9e32d9f3ec2f80f6a"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-zero-scale-geometric-gcd-h-selector","b3ec1785682b777290979fea4ed2fc798aafc79c1a3a5d673133ccab39b85329"]]
OBSERVED="70efcd0935f3f776771baa38a3abb21e424f218a368387440b8d951b2d331006"

from pathlib import Path
from hashlib import sha256
import signal
import sys

def deadline(sig,frame):
    raise SystemExit('static 12-second h-square selector cap')
signal.signal(signal.SIGALRM,deadline)
signal.setitimer(signal.ITIMER_REAL,12)

base=Path(sys.argv[1]) if len(sys.argv)==2 else Path(__file__).resolve().parent.parent
assert len(sys.argv)<=2
for name,hash_ in PINS:
    mf=(base/name/'SHA256SUMS').read_bytes()
    assert sha256(mf).hexdigest()==hash_,name
    for ent in mf.decode().splitlines():
        hx,rel=ent.split('  ',1)
        assert sha256((base/name/rel).read_bytes()).hexdigest()==hx,(name,rel)
assert sha256((base/PINS[2][0]/'replay.observed.txt').read_bytes()).hexdigest()==OBSERVED
p=47
class E:
    def __init__(self,a=0,b=0):
        if isinstance(a,E):
            assert not b
            self.a,self.b=a.a,a.b
        else:
            self.a,self.b=a%p,b%p
    def __eq__(self,z):
        z=E(z)
        return (self.a,self.b)==(z.a,z.b)
    def __neg__(self):
        return E(-self.a,-self.b)
    def __add__(self,z):
        if isinstance(z,J):return NotImplemented
        z=E(z);return E(self.a+z.a,self.b+z.b)
    __radd__=__add__
    def __sub__(self,z):
        if isinstance(z,J):return NotImplemented
        return self+-E(z)
    def __rsub__(self,z):
        if isinstance(z,J):return NotImplemented
        return E(z)+-self
    def __mul__(self,z):
        if isinstance(z,J):return NotImplemented
        z=E(z)
        # Actual residue root b^2=33b+33.
        c=33*self.b*z.b
        return E(self.a*z.a+c,self.a*z.b+self.b*z.a+c)
    __rmul__=__mul__
    def __truediv__(self,z):
        if isinstance(z,J):return NotImplemented
        z=E(z)
        c=E(z.a+33*z.b,-z.b)
        n=z*c
        assert n.b==0 and n.a!=0
        return self*c*pow(n.a,-1,p)
    def __rtruediv__(self,z):
        if isinstance(z,J):return NotImplemented
        return E(z)/self
    def __pow__(self,n):
        assert isinstance(n,int) and n>=0
        v=E(1)
        for _ in range(n):v=v*self
        return v
    def __repr__(self):
        return str((self.a,self.b))

class J:
    def __init__(self,*a):
        assert 1<=len(a)<=3
        self.a=tuple(E(v) for v in a)
    def __getitem__(self,k):
        return self.a[k]
    def __neg__(self):
        return J(*(-v for v in self.a))
    def __add__(self,z):
        z=j(z)
        return J(*(a+b for a,b in zip(self.a,z.a)))
    __radd__=__add__
    def __sub__(self,z):return self+-j(z)
    def __rsub__(self,z):return j(z)+-self
    def __mul__(self,z):
        z=j(z)
        return J(*(sum((self[k]*z[i-k] for k in range(i+1)),E())
                    for i in range(min(len(self.a),len(z.a)))))
    __rmul__=__mul__
    def __truediv__(self,z):
        z=j(z)
        assert z[0]!=0
        c=[]
        for i in range(min(len(self.a),len(z.a))):
            c.append((self[i]-sum((c[k]*z[i-k] for k in range(i)),E()))/z[0])
        return J(*c)
    def __rtruediv__(self,z):return j(z)/self
    def __pow__(self,n):
        assert isinstance(n,int) and n>=0
        v=j(1)
        for _ in range(n):v=v*self
        return v
    def drop1(self):
        assert self[0]==0 and len(self.a)>1
        return J(*self.a[1:])
def j(z):
    return z if isinstance(z,J) else J(z,0,0)

b=E(0,1)
assert pow(-2%p,(p-1)//2,p)==p-1 and 7*b*b+4*b+4==0
s=25+28*b
t=J(0,1,0)
p5=lambda X:132*X**5-330*X**4+300*X**3-120*X*X+20*X-1
A,B=p5(2*t),p5(t)
h1,h2,h3=3-40*t,-2*(4752*t**5-5280*t**4+1800*t**3-240*t*t+1),-528*t**5
Qt=528*t**4-528*t**3+180*t*t-24*t+1
f=lambda X:X*X*(2-X)

def params(r):
    kap=(2+h1*r+h2*r*r+h3*r**3)/(3*A*f(r))
    K2=h3+3*A*kap
    a=4*K2/A
    e=-(h2-6*A*kap+r*K2)/K2
    j0=-2/(r*K2)
    q=-80*Qt/(K2*(2-r))
    Q2=4-2*e+j0
    assert Q2.a==(t*q).a
    xi=(e-2)/j0
    gamma=20-8*e+3*j0
    D2=-11+16*B/A+12*kap
    DX=-3+12*kap
    return a,e,j0,q,Q2,xi,gamma,D2,DX

# Auxiliary fixed-b expansion only: the exact rational formula has
# both a numerator and denominator with a common factor t.
r0=j(b)
a0,e0,j0,q0,Q20,xi0,ga0,D20,DX0=params(r0)
N0=D20/a0+ga0*(xi0*r0-1)/4
U0=r0*(1-2*xi0)
zf=-N0.drop1()/U0.drop1()
zc=(3*b+1)/(4*b+2)
assert zf[0]==zc
zeta=J(zf[0],zf[1]+2*s/(4*b+2)**2)

# Actual first ray, with true O(t^2) difference from b+s*t. Only its
# coefficients through order one are used, besides the fixed-b quotient.
r=J(b,s,0)
a,e,jc,q,Q2,xi,gamma,D2,DX=params(r)
denq=(2*b+1)*(2-b)
assert q[0]==-80*b*b/denq
assert q[1]==q[0]*(-24+40*b/denq)-80*b*(3*b+4)*s/(denq**2)
beta=gamma/4-2*zeta
ell=DX-a*zeta
pi=a*r*beta/ell
chi=1-3*jc/(2*pi)
E0=2*zeta-2*chi/3-3*e+3*jc/2+j(14)/3
Lc2=(gamma+2-e-4*chi)/5
d=-b/(2*b+1)
alpha=2-d
omega=43+7*d
assert 15*d*d+12*d+4==0
assert (jc[0],e[0],pi[0],E0[0],Lc2[0])==(2*d,2+d,E(4),-1-d/2,E())
assert (4-e[0])==alpha
EB2=3*jc*(16+a*(2-r)*4*E0/5)+a*Lc2*(8*r*beta+2*jc*(r-2))
assert EB2[0]==0
dx=16*(d-1)*(2-omega)/5
assert dx!=0
eta=-EB2[1]/dx
T0=pi[0]*q[0]/jc[0]
Tc=-(xi*pi)[1]
Lc_at=Lc2[1]+eta*(d-2)/5
dg=3*jc[0]*T0+pi[0]*D2[0]*Lc_at
assert D2[0]!=0 and q[0]!=0
L0=(320-20*T0)/D2[0]
L1=(-20*Tc-15*T0-DX[0]*L0)/D2[0]
S21=alpha/(3*q[0])
S22=(alpha+1)/(3*q[0])
Ts=T0*(L0*S22+L1*S21)
c=3*alpha/q[0]
P=L0*S21
assert c*L0==-24/d
aa,bb,cc,dd=c*P,P-E(4)/3,4-c*Ts,-Ts
rhs0,rhs1=12*P,4*L0-12*Ts
det=aa*dd-bb*cc
print('paid quadratic h jet: q, q derivative, zeta derivative, T(2)/t, Tprime(2)/t',
      q[0],q[1],zeta[1],T0,Tc,flush=True)
print('actual tenth eta and scaled head pivot; old square coefficient determinant',
      eta,dg,det,flush=True)
if dg==0 or det==0:
    print('nonunit physical guard; no exclusion or pole inference',flush=True)
    raise SystemExit(0)
v10=-4*eta+pi[0]*Lc_at*(q[0]+alpha*eta)*a[0]*(2-b)/dg
K=(rhs0*dd-bb*rhs1)/det
u=(aa*rhs1-cc*rhs0)/det
assert aa*K+bb*u==rhs0 and cc*K+dd*u==rhs1
P10=v10*S21
residual=4*(K-v10)+eta*(P10*(c*K+u-12)-4*u/3)
print('true scaled tenth head, old K,u, and original square residual',
      v10,K,u,residual,flush=True)
print('first original square residue obstruction',residual!=0,flush=True)
