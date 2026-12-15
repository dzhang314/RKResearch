#!/usr/bin/env python3
"""Exact arithmetic replay for DIRK14-TEN-CLOCK-BB.md.

Requires SymPy. No files are read or written.
"""

from math import factorial
from sympy import (
    Matrix, Poly, Rational as Q, Symbol, ZZ, binomial, cancel, expand,
    factor, fraction, gcd, gcd_list, interpolate, invert, prod, resultant,
    symbols, together,
)
from sympy.utilities.exceptions import SymPyDeprecationWarning
import warnings
warnings.filterwarnings("ignore", category=SymPyDeprecationWarning)


def den(z, k):
    return prod(z + i for i in range(1, k + 1))


def prim(i, b):
    return prod(i + h for h in range(1, b + 1))


u, r, t, x, z, s = symbols("u r t x z s")
Q0 = Q(0)
# A full quartic low model has coefficients 1,u,r u^2,r(9r-1)u^3/18.
a = [1, u, r*u**2, r*(9*r-1)*u**3/18]
mu = {2:-2*(3*r-1)*(9*r-4)/315, 3:-(9*r-4)/105,
      4:-Q(4,35), 5:Q(6,7), 6:-Q(12,7)/r, 7:18/(r*(9*r-1))}
m = {i:mu[i]*u**(4-i) for i in mu}
m[1] = factor(sum((-1)**i*binomial(6,i+1)*m[2+i]*den(2+i,7)
                  for i in range(6))/den(1,7))
S0 = sum(a[i-1]*m[i] for i in range(1,5))
assert factor(sum(a[i-1]*m[i+1] for i in range(1,5))) == u**2*(9*r-2)**2/315
W = [1, -(9*r-4)*u/2, -(9*r-4)*u**2/9, -r*(9*r-4)*u**3/36]
assert factor(sum((W[i-1]-a[i-1])*m[i] for i in range(1,5))) == u**3*(9*r-2)**3/945

# Binomial low corner: opposite middle model from the four moment zeros.
h = [1, -21, Q(361,3), -Q(1495,6), Q(1001,6)]
B = prod(z-i for i in [4,5,7,8])
assert cancel(sum(h[i-1]*factorial(i)*den(z,6)/den(z,i+1)
                  for i in range(1,6))) == expand(B)
mm = lambda j: B.subs(z,j)/den(j,6)
assert factor(-2*mm(3)/mm(6)) == -220
U, V = symbols("U V")
f = (361*U+2990)*V+30030
g = 189*U**2-21*U*V+722*U+1495
j = (U*V*(4*V-27*U)*(9*U-V)-126*U*V*(9*U-V)
     -3249*U*V-8970*V-45045)
N = [
    factor(-k*r*(9*r-1)*sum(h[i-1]*u**(5-i)*mu[i+2]/prim(i,b)
                           for i in range(1,6)))
    for b,k in [(0,105),(1,210),(2,630)]
]
def uv(P):
    return P.subs({U:r*u,V:(9*r-1)*u}, simultaneous=True)
assert expand(N[2]-uv(j)) == 0
assert expand(N[0]-3*N[1]+2*N[2]+3*uv(f)) == 0
assert expand(N[1]-N[2]+uv(2*V*g+2*f)) == 0
F = resultant(f,g,V)
R = resultant(f,j,V)
assert Poly(F,U).degree() == Poly(F,U,modulus=17).degree() == 3
assert Poly(R,U).degree() == Poly(R,U,modulus=17).degree() == 5
assert gcd(Poly(F,U,modulus=17),Poly(R,U,modulus=17)).degree() == 0

# A middle model with no linear term: G_m is JG, normalized at exponent 2.
c = {i+1: Q(2,i+1)*a[i-1] for i in range(1,5)}
M = Matrix([[Q(1,prim(i,b)) for i in range(2,6)]
            for b in range(1,4)]).nullspace()[0]
assert tuple(M) == (-Q(5,28),Q(15,14),-Q(15,8),1)
P = (interpolate([(i+3,M[i-2]*den(i+3,6)/c[i])
                  for i in range(2,6)],z)
     +s*prod(z-i for i in (5,6,7,8)))
def mid_read(n,b):
    return factor(sum(c[i]*P.subs(z,i+n)/den(i+n,6)/prim(i,b)
                      for i in range(2,6)))
N21, N11 = mid_read(2,1), mid_read(1,1)
assert factor(N21.diff(s)) == Q(1,18900)
sol = factor(-18900*N21.subs(s,0))
numerator = lambda w: fraction(factor(w))[0]
E1 = numerator(N11.subs(s,sol))
S = [factor(mid_read(n,0).subs(s,sol)) for n in range(4)]
E2 = numerator(S[0]*S[2]-S[1]**2)
E3 = numerator(S[0]*S[3]-S[1]*S[2])
P0 = Poly(gcd(resultant(E1,E2,u),resultant(E1,E3,u)),r).sqf_part().monic()
roots = [Q(1,3),Q(1,4),Q(4,9),Q(8,33),Q(11,45),Q(13,54),Q(20,81)]
assert P0 == Poly(prod(r-v for v in [0,Q(1,9)]+roots),r)
vals = {Q(1,4):-12,Q(8,33):-Q(33,2),Q(11,45):-15,
        Q(13,54):-18,Q(20,81):-Q(27,2)}
for q in roots:
    G = Poly(gcd_list([P.subs(r,q) for P in [E1,E2,E3]]),u).sqf_part().monic()
    assert G.as_expr() == (u-vals[q] if q in vals else 1)
    if q in vals:
        assert factor(S[0].subs({r:q,u:vals[q]})) == Q(1,56)
        assert factor((S[1]-S[0]).subs({r:q,u:vals[q]})) == 0

# Exceptional clock family.
D = 429*x**6-1287*x**5+1485*x**4-825*x**3+225*x**2-27*x+1
E = factor(105*t**3*x**3*(t+1)*(t+2)
           *(S0+u**3*(9*r-2)**3/945).subs({r:(t+2)/9,u:-3/(x*t)}))
assert Poly(E,x,t,domain=ZZ).degree(t) == 6
p=1237
rat=lambda q:int(q.as_numer_denom()[0])*pow(int(q.as_numer_denom()[1]),-1,p)%p
poly=lambda expr:Poly(expr,t,modulus=p)
arr=lambda P,d:[int(P.nth(i))%p for i in range(d)]
F=Poly(D,x,modulus=p).factor_list()[1]
assert len(F)==6 and all(a.degree()==1 and k==1 for a,k in F)
xs=[int((-a.monic().nth(0))%p) for a,k in F]
assert xs == [1054,803,731,507,435,184]
T=Matrix([[Q(factorial(z)*factorial(i),factorial(z+i+1))
           for i in range(1,7)] for z in range(2,8)]).inv()
data=[]
for X in xs:
    e=poly(E.subs(x,X)).monic()
    assert e.degree()==6 and all(e.eval(i)!=0 for i in [0,-1,-2])
    k={}
    for i in range(2,8):
        f0,f1=fraction(factor(m[i].subs({r:(t+2)/9,u:-3/(X*t)})))
        k[i]=(poly(f0)*invert(poly(f1),e)).rem(e)
    k[1]=sum((rat((-1)**i*binomial(6,i+1)*den(2+i,7)/den(1,7))*k[2+i]
              for i in range(6)),poly(0)).rem(e)
    H=[sum((rat(T[i,z-2])*k[z] for z in range(2,8)),poly(0)).rem(e)
       for i in range(6)]
    data.append((e,k,H))

# Gcd over each irreducible left factor field of F_p[t].
def check_field(f,Lfib,rights):
    d=f.degree()
    mod=arr(f.monic(),d)
    zero=(0,)*d
    one=(1,)+(0,)*(d-1)
    add=lambda a,b:tuple((a[i]+b[i])%p for i in range(d))
    sub=lambda a,b:tuple((a[i]-b[i])%p for i in range(d))
    sc=lambda a,b:tuple(a[i]*b%p for i in range(d))
    def mul(a,b):
        q=[0]*(2*d-1)
        for i,A in enumerate(a):
            for j,B in enumerate(b):
                q[i+j]+=A*B
        for i in range(2*d-2,d-1,-1):
            for j in range(d):
                q[i-d+j]-=q[i]*mod[j]
        return tuple(q[i]%p for i in range(d))
    def inv(a):
        n=p**d-2
        y=one
        while n:
            if n&1:
                y=mul(y,a)
            a=mul(a,a)
            n//=2
        return y
    def trim(v):
        while v and v[-1]==zero:
            v.pop()
        return v
    def egcd(a,b):
        a,b=trim(a[:]),trim(b[:])
        while b:
            lead=inv(b[-1])
            while len(a)>=len(b):
                n=len(a)-len(b)
                q=mul(lead,a[-1])
                for k in range(len(b)):
                    a[n+k]=sub(a[n+k],mul(q,b[k]))
                trim(a)
            a,b=b,a
        return a
    m0=[tuple(arr(Lfib[z].rem(f),d)) for z in range(1,8)]
    for e,_,H in rights:
        A=[sc(one,k) for k in arr(e,7)]
        P,Q=[zero]*6,[zero]*6
        for i in range(6):
            for j,k in enumerate(arr(H[i],6)):
                P[j]=add(P[j],sc(m0[i],k))
                Q[j]=add(Q[j],sc(m0[i+1],k*pow(i+2,-1,p)))
        assert len(egcd(egcd(A,P),Q))==1
    return len(rights)

checks = sum(check_field(f,k,data) for e,k,_ in data
             for f,_ in e.factor_list()[1])
assert checks==108
print("binomial, primitive middle, and 108 exceptional-family gcd checks passed")
