from hashlib import sha256
from pathlib import Path
from flint import fmpz_mod_poly_ctx

base = Path(__file__).resolve().parent.parent
source, fixed, model = (base/n for n in (
    'erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-odd-no-old-marker-filled-degree-thirteen-true-tenth-guard',
    'erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-odd-no-old-marker-shallow-filled-degree-thirteen-canonical-f-selector',
    'erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-generic-finite-scales',
))
def verify(path,digest):
    assert sha256(path.read_bytes()).hexdigest() == digest, path
verify(source/'SHA256SUMS','299be19856b450b5a5024d0c12c096fc60648ac534638e7abb10374fd9e2ec40')
verify(fixed/'SHA256SUMS','f4957cda492bd5a0ac2818807fc4b8b6577eeaa30ccbb52c558ec4b924b814e9')
verify(fixed/'OBSERVED.txt','e8f5dbf7188abae7797d4db06bfb635a128809b5e7e106d934f39e72f5967ec8')
verify(fixed/'RECEIPT.sha256','befd2c95cb0cb7bd863e428bb9e42e29c05e2183d591a823975f801cdf1aeb74')
verify(model/'SHA256SUMS','7452359a978a0ffa796766fa828603f42c67e7065e08f25fd7b9268b2109e5d9')
verify(model/'replay.py','60832ed403fee3b42f985bf6d50b88ed2a128916cf5ec74596a08aeb426ea9c3')

p = 47
U = fmpz_mod_poly_ctx(p)
t = U.gen()
support = U([9,7,22,20,44,26,12,14,41,43,40,30,1,1])
def R(a):
    return U(a%p) if isinstance(a,int) else a%support
def c(a,b=1):
    return U(a*pow(b,-1,p)%p)

def power(x,n):
    y = U(1)
    while n:
        if n&1:
            y = y*x%support
        x = x*x%support
        n >>= 1
    return y
z=t
for j in range(13):
    z=power(z,p)
    if j==0:
        assert (z-t).gcd(support).degree()==0
assert support.degree()==13 and z==t

def inv(x,name='nonzero coefficient'):
    x=R(x)
    if x==U(0):
        print('OPEN nonunit guard',name,flush=True)
        raise SystemExit(0)
    a,b=support,x
    q,s=U(0),U(1)
    while b.degree()>=0:
        d,e=divmod(a,b)
        a,b,q,s=b,e,s,(q-d*s)%support
    assert a.degree()==0
    y=R(q*pow(int(a[0]),-1,p))
    assert R(y*x)==U(1)
    return y

def d5(x):
    return 132*x**5-330*x**4+300*x**3-120*x**2+20*x-1
Qt=528*t**4-528*t**3+180*t**2-24*t+1
L=R(-40*t*Qt)
V0=R(20*t*t*Qt.derivative())
W=R(V0-L)
Ct=R(5*t**5+8*t**4+11*t**3+36*t**2+t+7)
T0=R(6-40*t)
E0=R(L*(7*T0-8*Ct)+576*W*W)
E1=R(L*(7*(T0*T0-8*L)-8*Ct*T0+32*(15*t-7)*W))
v=R(-E0*inv(E1,'filled E1'))
assert R(v+U([24,37,29,23,3,1,20,2,45,15,10,29,33]))==U(0)
r=R(2*v*inv(1+v,'1+v'))
assert r==U([34,30,13,11,24,39,40,27,4,34,31,34,40])
s=R(W*inv(2*L*v,'2Lv'))
assert R(8*L*v*v+T0*v+1)==U(0)
b0=R(W*inv(L,'L'))
assert R(7*L*v**3+Ct*v**2+c(1,2)*(15*t-7)*b0*v+9*b0*b0)==U(0)
A,B=R(d5(2*t)),R(d5(t))
inv(t*A*r*(2-r)*L*(t-7)*(t-11)*(t-24),'paid scale and leftover units')

class XP:
    # Small normalized-X polynomials over the guarded univariate quotient.
    def __init__(self, value=0):
        if isinstance(value, XP):
            self.a = value.a
            return
        self.a = [R(v) for v in (value if isinstance(value, (list, tuple)) else [value])]
        while self.a and self.a[-1].degree() < 0:
            self.a.pop()

    def degree(self):
        return len(self.a)-1

    def __getitem__(self, j):
        return self.a[j] if 0 <= j < len(self.a) else R(0)

    def __eq__(self, y):
        return self.a == XP(y).a

    def __add__(self, y):
        y = XP(y)
        return XP([self[j]+y[j] for j in range(max(len(self.a),len(y.a)))])
    __radd__ = __add__

    def __neg__(self):
        return XP([-e for e in self.a])

    def __sub__(self, y):
        return self + (-XP(y))

    def __rsub__(self, y):
        return XP(y) + (-self)

    def __mul__(self, y):
        y = XP(y)
        if not self.a or not y.a:
            return XP()
        out = [R(0) for _ in range(len(self.a)+len(y.a)-1)]
        for i, a in enumerate(self.a):
            for j, b in enumerate(y.a):
                out[i+j] = R(out[i+j]+a*b)
        return XP(out)
    __rmul__ = __mul__

    def __pow__(self, n):
        assert n >= 0
        u = XP(1)
        for _ in range(n):
            u = u*self
        return u

    def eval(self, y):
        result = R(0)
        y = R(y)
        for e in self.a[::-1]:
            result = R(result*y+e)
        return result

    def qr(self, y):
        y = XP(y)
        assert y.a
        if self.degree() < y.degree():
            return XP(), self
        r = self.a.copy()
        q = [R(0) for _ in range(self.degree()-y.degree()+1)]
        b = inv(y.a[-1])
        for j in reversed(range(len(q))):
            q[j] = R(r[j+y.degree()]*b)
            for i, v in enumerate(y.a):
                r[j+i] = R(r[j+i]-q[j]*v)
        return XP(q), XP(r)

    def exact(self, y):
        q, r = self.qr(y)
        assert r.degree() == -1 and XP(y)*q == self
        return q

def cc(f):
    return tuple(int(z) for z in f.coeffs())
def format_x(f):
    return tuple(cc(z) for z in f.a)
def gr(f,g):
    while g.degree()>=0:
        f,g=g,f.qr(g)[1]
    assert f.degree()>=0
    return f*inv(f.a[-1],'polynomial gcd leading coefficient')

X = XP([0,1])
h0,h3,Ch=R(3-40*t),R(-528*t**5),R(20*t-2-20*t*Qt)
K=R((2+h0*r+Ch*r*r)*inv(r*r*(2-r),'r²(2-r)'))
e=R((2+h0*r)*inv(r*r,'r²')*inv(K,'harmonic K'))
j=R(-2*inv(K*r,'K r'))
jc=R(K*j)
a=R(4*K*inv(A,'A'))
kap=R((K-h3)*inv(3*A,'3A'))
xi=R((e-2)*inv(j,'harmonic j'))
gamma=R(20-8*e+3*j)
Q=X**2-X*e+j
Q2=Q.eval(2)
inv(Q2,'Q(2)')
D=-3*X+R((16*B-5*A)*inv(A,'A'))+(X-1)*R(12*kap)
zeta=R(-(D.eval(2)+c(1,4)*a*gamma*(xi*r-1))*inv(a*r*(1-2*xi),'a r(1-2xi)'))
beta=R(c(1,4)*gamma-2*zeta)
ell=R(D[1]-a*zeta)
pi=R(a*r*beta*inv(ell,'late leader l'))
chi=R(1-3*j*inv(2*pi,'late product 2pi'))
lplus=R(Q2*inv(2*zeta-c(2,3)*chi-3*e+c(3,2)*j+c(14,3),'ell-plus denominator'))
lzero=R(chi*lplus)
T=X**2-X*R(2+xi*pi)+pi

f=X**2*(2-X)
S0=(X-1)*Q
J1=(X-r)*a
J=S0*J1
KV=(14-3*X**2-3*X)*c(1,12)+((X-1)*((3*X-7)*Q2+Q)).exact(X-2)*inv(3*Q2,'KV 3Q2')
Mp=(X-1)*c(4,5)-(X-2)*lplus
M0=(X-2)*R(c(4,5)*zeta-lzero)+R(c(1,5)*(gamma+2-e))
Lc=M0-Mp*chi
Dg=T*R(3*j)+D*Lc*pi
Cp=2*X*(X-2)+KV*R(12*lplus)+D*Mp
Ep=X**2*R(4*lplus*inv(Q2,'Ep Q2'))+J1*Mp
Hg=f*Dg+Lc*J*pi
Hp=f*Cp+S0*Ep
LB=(X**2*D*R(4*lplus*inv(Q2,'LB Q2'))-(2*X*(X-2)+KV*R(12*lplus))*J1).exact(T)
B10=Ep*R(3*j)+Lc*LB*pi
assert Dg*Hp-Cp*Hg==S0*T*B10 and B10.degree()<=2
if B10.degree()!=2:
    print('OPEN leading coefficient of actual B10 drops; possible tenth pole',flush=True)
    raise SystemExit(0)
inv(B10[2],'B10 quadratic leader')

xx=X*R(t)
DP=132*xx**5-330*xx**4+300*xx**3-120*xx**2+20*xx-1
P=DP*R(-4*inv(3*A,'P 3A'))
Nold=f*D+J
assert (X-2)*Nold==12*P+X**3*(3*X**2-15*X+20)
Sc=S0*K
Zc=XP([beta,zeta])*K
Gc=f*Zc+X*Sc
Ap=(X-2)*(Sc-X*(X-2)*Zc)
Bp=X**2*(3*X**2-15*X+20)
LD=1+X*s
LZ=(Ap*LD+DP*R(2*jc)).exact(Bp)
assert LZ.degree()<=1
H=Gc*LD-Nold*LZ
I=Zc*LD-D*LZ
head_ratio=H.exact(P)
assert head_ratio.degree()==0 and I.degree()<=2
assert R(H.eval(2)+4*I.eval(2))==U(0)
Gleft=H*Dg-I*Hg
Gright=H*Cp-I*Hp
g=gr(gr(B10,Gleft),Gright)
print('fixed t field, paid old coefficients and true quadratic leader; B10',format_x(B10),flush=True)
print('undivided head comparison gcd',format_x(g),'degree',g.degree(),flush=True)
if g.degree()==0:
    print('no actual tenth residue in any extension',flush=True)
elif g.degree()==2:
    disc=R(g[1]*g[1]-4*g[0])
    if disc!=U(0) and power(disc,(p**13-1)//2)==U(p-1):
        print('irreducible quadratic tenth factor; no actual root in an odd extension',flush=True)
    else:
        print('necessary tenth support only',flush=True)
else:
    print('necessary tenth support only',flush=True)
