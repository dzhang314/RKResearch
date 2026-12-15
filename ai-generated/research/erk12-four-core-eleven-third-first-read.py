from sympy import ZZ,QQ
from sympy.polys.rings import ring
R,r,s,z=ring('r,s,z',QQ)
o=R.one
def J(f):
    return [0]+[v*QQ(1,i+1) for i,v in enumerate(f)]
def X(f):
    return [0]+f
def det(rows):
    if len(rows)==1: return rows[0][0]
    return sum((-1)**i*x*det([row[:i]+row[i+1:] for row in rows[1:]])
               for i,x in enumerate(rows[0]) if x)
H=[0,0,0,10*r,-15*r-5,6*r+9,-4*o]
T=[0,-o,20*z,-120*z**2,300*z**3,-330*z**4,132*z**5]
Q=[0,-r*s,r+s+r*s,-(1+r+s),o]
G,L=J(Q),J(X(Q))
def lam(f,extra=0):
 return sum((i+1)**extra*i*v*(r**(i-1)*s**2*(s-1)**2+(s-r)**2*r**2*s**2+s**(i-1)*r**2*(r-1)**2)
            for i,v in enumerate(f) if i)+(2**extra)*f[1]*(s-r)**2*(s-1)**2*(r-1)**2
assert not lam(G) and not lam(L)
E=lam(H).exquo(2*r**2*s**2)
P=lam(T); W=lam(T,1)-2*P
A=det([f[2:7] for f in (G,L,X(G),X(L),X(T))])
def row(i):
    p=3*i**2-2*(1+r+s)*i+(r+s+r*s)
    q=2*p+i*(6*i-2*(1+r+s))
    return [i*p,q,i*q]
B=det([row(i) for i in (o,r,s)])
D,Z,S,U=ring('z,s,r',ZZ)
def integral(f):
    return f.clear_denoms()[1].set_ring(D).primitive()[1]
e,p,w,a,b=map(integral,(E,P,W,A,B))
w=w.exquo(S*U*Z)
e=e.drop(Z)
def sat(f):
    factors=[t for g in f.ring.gens for t in (g,g-1)]
    if f.ring.ngens==2:
        s,r=f.ring.gens
        factors.append(s-r)
    for t in factors:
        while f and not f.rem(t): f=f.exquo(t)
    return f.primitive()[1]
def project(f):
    return sat(e.resultant(sat(f)))
J0=sat(w.resultant(p))
P0=sat(e.resultant(J0))
F=P0.factor_list()[1]
from sympy import Poly,symbols
x=symbols('x')
def poly(f,t):
    return Poly(sum(int(a)*x**i*t**j for (i,j),a in f.items()),x,modulus=mod)
def red(f,t,u):
    return Poly(sum(int(a)*x**i*t**j*u**k for (i,j,k),a in f.items()),x,modulus=mod)
def test(t,r,s):
    inv=lambda i: pow(i,-1,mod)
    q=[0,-r*s,r+s+r*s,-(1+r+s),1]
    def prim(f): return [0]+[v*inv(i+1)%mod for i,v in enumerate(f)]
    G,L=prim(q),prim([0]+q)
    def m(f): return [sum(v*pow(t,7-i,mod)*inv((i+j+1)*(i+j+2)) for i,v in enumerate(f))%mod for j in range(3)]
    def ell(f):return det([m(prim(G)),m(prim(L)),m(f)])%mod
    return (ell(G)*ell([0]+L)-ell(L)*ell([0]+G))%mod

for (f,m),(degree,mod,t,u,x0) in zip(F,[(5,47,22,6,None),(76,43,9,10,36)],strict=True):
    assert f.degree()==degree
    assert int(f(t))%mod==0 and int(f.diff(f.ring.gens[0])(t))%mod
    eq=poly(e,t)
    assert eq.degree()==3 and eq.gcd(poly(J0,t))==Poly(x-u,x,modulus=mod)
    ph=red(p,u,t)
    V=red(w,u,t)
    if degree==5:
        # p-zp'/5 has degree at most four before reduction.
        assert ph.degree()==4 and V.degree()==3 and V.gcd(ph).degree()==0
    else:
        assert V.degree()==4 and V.nth(0) and V.gcd(ph)==Poly(x-x0,x,modulus=mod)
        assert test(x0,t,u)==10
print('PASS: both factors excluded')
