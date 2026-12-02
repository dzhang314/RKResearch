"""Exact Jacobi inversion for known proper height contacts."""
from fractions import Fraction as Q
from functools import cache
from math import comb
from sympy import Poly,jacobi,symbols
X=symbols("X")

@cache
def G(j):
    p=Poly(jacobi(j,1,1,2*X-1),X).monic()
    return tuple(Q(p.nth(i))for i in range(j+1))

def norm(j):
    return Q(j+1,(2*j+3)*(j+2)*comb(2*j+2,j)**2)

def scalar_sums(m,eta,cast=Q):
    zero=eta*0
    return [sum((cast(a)*eta**i*m[i]for i,a in enumerate(G(k))),zero)for k in range(len(m))]

def invert(S,d,cast=Q):
    """Caller supplies live S[d]; exact reconstruction iff the high sums vanish."""
    beta=-cast(norm(d))/S[d]
    levels=[-beta*S[j]/cast(norm(j))for j in range(d)]+[cast(1)]
    coef=[sum((levels[k]*cast(G(k)[i])for k in range(i,d+1)),cast(0))for i in range(d+1)]
    return beta,coef

def moments(y,h):
    zero=y[0]*0
    one=zero+1
    def prod(z):
        r=one
        for a in z:r=r*a
        return r
    w=[v/(h[j]*prod(v-u for i,u in enumerate(y)if i!=j))for j,v in enumerate(y)]
    return [sum((v*t**j for v,t in zip(w,y)),zero)for j in range(len(y)+1)]

def regular_ninth(C,H):
    """Actual two-gate regular target: no old receiver assumption asserted here."""
    X=C.X; p=H.p6; M=X*C.hull(H.nodes)
    n=p[6];C.guard(n)
    m=(p[5]-n*M[6])/n
    d=X-m
    f=(n*M-d*p).cut(5)
    L=(H.R-m*H.Q+3*H.h*(1-m)+H.la*f[3]+H.P*f[4]+H.C*f[5]).cut(3)
    A=(f*L-d*C.J(f)).quo(M,True).cut(1)
    C.guard(f[5]);C.guard(L[3]);C.guard(A[1])
    assert 0 in (A[1]-f[5]*L[3]).v
    t=-A[0]/A[1]
    for x in (t,M(t),d(t),f(t)):C.guard(x)
    h=-f(t)/d(t)
    p7=p-M*(n/d(t))
    assert 0 in (p7(t)-h).v
    return t,h,p7
