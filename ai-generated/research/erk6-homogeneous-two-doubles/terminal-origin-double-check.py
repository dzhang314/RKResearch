import sympy as s

from scalar_quotient_arithmetic import (
    E, S, a, b, ma, mb, mx, nonzero_singleton_pairs, polynomial_resultant,
    primitive_norm_numerator as nn, trim, x, xx,
)

L,WaB,WxA,WxB,V,W00=nonzero_singleton_pairs()
# use s = x+S and all the paid RHS
ell=6*(x+S)-11
G=WaB/mb

def rf(v):return s.Poly(v.norm().numer.as_expr(),s.Symbol('x'),domain='QQ')
def gcd(a,b):return s.gcd(a,b).monic()
cases=((-1,-2,ell),(-2,-1,ell),(ell,-1,-2))
for (lam,eta,nu),wanted in zip(cases,[(30,26),(30,26),(30,28)]):
    t=-E(lam)/xx
    H=xx*(xx-a)*(xx-b)/(a*G*E(eta)*E(nu))
    J4=(-1/E(eta)-1/E(nu)-H*b/(xx*(xx-b)))*xx*(xx-a)/a
    E5=b/(G*a)+J4/(H*G)+WxB/(V*H)+(t*mx*(1-xx)-mx)/V-6
    C111=a*b*xx*G*WxB+xx*xx*V*(a*J4+b*H)-E(1)/48
    q,r=rf(E5),rf(C111)
    assert (q.degree(),r.degree())==wanted and gcd(q,r).degree()==0
    print(4,lam,wanted,1)

def res(A,B,C,D,E,F):
    return (A*F-C*D)**2-(A*E-B*D)*(B*F-C*E)
from itertools import permutations
for lam,eta,nu in permutations((-1,-2,ell)):
    t=-E(lam)/xx; G=-xx*(xx-a)/(a*E(eta)); J4=WaB/mb
    C=t/(720*G*a); Q=(mb,-WxB,C)
    E5=(720*G*a*mb*(1-b),xx/(G*a)+720*G*a*V/t-6,J4/G)
    F=(a*b*xx*mb*G,xx*xx*V*G*a+xx*xx*b*C-E(1)/48,a*b*xx*C*J4)
    q,r=rf(res(*Q,*E5)),rf(res(*Q,*F))
    wanted=(42,42) if lam==ell else (38,34)
    X=s.Symbol('x'); expected=(10*X*X-12*X+3)**2 if lam!=ell and eta!=ell else X**0
    assert (q.degree(),r.degree())==wanted
    assert gcd(q,r)==s.Poly(expected,X,domain='QQ').monic()
    print(3,lam,eta,wanted,s.factor(gcd(q,r).as_expr()))

X=s.Symbol('x')
H=WaB/mb
C=1/(720*H*xx)
cases=((-1,-2,ell),(-2,-1,ell),(ell,-1,-2))
for (lam,eta,nu),degrees in zip(cases,[(58,62),(52,54),(102,100)]):
    t=-E(lam)/xx;K0=t*C;sl=E(eta)+E(nu)
    p=[-(xx-a)*K0*K0/mb,(xx-a)*K0*WxB/mb,sl*K0*H,(xx-b)*WxA,-(xx-b)*ma]
    eq=[-K0*K0/mb,K0*(H*a/xx+WxB/mb),-6*K0*H,WxA+t*H*mb*(1-b),-ma]
    q=[-xx*xx*b*K0*K0/mb,a*b*xx*H*K0+xx*xx*b*K0*WxB/mb,-E(1)/48,xx*xx*a*WxA+a*b*xx*H*mb,-xx*xx*a*ma]
    E3=trim([v-w/(xx-b) for v,w in zip(eq,p)])
    F3=trim([v-a*xx*xx*w/(xx-b) for v,w in zip(q,p)])
    r5=1-(1-xx)*t
    O=[r5*(2*b-1)*K0,r5*((2*xx-1)*V+(2*a-1)*WxA)-t*W00,-r5*(2*a-1)*ma]
    aa=nn(polynomial_resultant(E3,O));bb=nn(polynomial_resultant(F3,O))
    gcd=s.gcd(aa,bb).monic()
    expected=(60*X**3-110*X**2+60*X-9)**4 if lam==ell else X**0
    assert (aa.degree(),bb.degree())==degrees
    assert gcd==s.Poly(expected,X,domain='QQ').monic()
    print(2,lam,degrees,s.factor(gcd.as_expr()),flush=True)
