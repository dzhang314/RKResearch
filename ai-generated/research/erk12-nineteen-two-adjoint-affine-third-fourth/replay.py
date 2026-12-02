"""Exact characteristic-zero polynomial identities for the two-adjoint affine tail.

Requires SymPy; no fixed or unknown real clock is specialized here.
"""

from sympy import cancel, symbols, sympify

w,z,x = symbols("w z x")


def verify(f,g):
    assert cancel(f-g) == 0


def Q(t):
    return t*(t-1)


def B(t):
    return Q(t)*(t-w)


def JX(t):
    return sympify(t)**2/2


def JQ(t):
    t = sympify(t)
    return t**2*(2*t-3)/6


def JB(t):
    t = sympify(t)
    return t**2*(3*t**2-4*(w+1)*t+6*w)/12


def JXB(t):
    t = sympify(t)
    return t**3*(12*t**2-15*(w+1)*t+20*w)/60


a,b = (w-z)/(w-1),(z-1)/(w-1)
D = b*(JB(w)*JXB(z)-JXB(w)*JB(z))
N = a*(JB(z)*JXB(1)-JXB(z)*JB(1))
M = a*b*(JB(w)*JXB(1)-JXB(w)*JB(1))
verify(JB(1)*JXB(w)-JB(w)*JXB(1),-w**3*(w-1)**3/120)
verify(M,-w**3*(z-w)*(w-1)*(z-1)/120)
H = lambda J: M*J(z)-a*D*J(1)-b*N*J(w)
A = w*(H(JQ)-(w-1)*H(JX))
verify(H(JQ),-w**2*z**2*(z-w)**2*(z-1)**3/120)
verify(A,w**4*z**2*(z-w)**3*(z-1)**2/120)
g = w**2-4*w+1
verify(N*A-D*H(JQ),
       -w**4*z**4*(z-w)**4*(z-1)**4*(g*z+w*(w+1))/(7200*(w-1)))

r = -(2*w-1)/(w**3*(w-2))
z0 = -w*(w+1)/g
tau = w**3*(w-2)*(w+1)**2*(5*w**2-14*w+5)/g**4
verify((H(JQ)/A).subs(z,z0),r)
verify((D/M).subs(z,z0),tau)


def L(jx,jq,jb):
    bz = B(z0)
    return jx-(r*w-1)*(jq-Q(z0)*jb/bz)/(r*Q(w))-(z0-tau)*jb/bz


def h(t):
    return cancel(L(JX(t),JQ(t),JB(t)))


def j(t):
    return cancel(JXB(t)-z0*JB(t))


def I(f):
    return ((w-x)*f(1)+r*(x-1)*f(w))/(w-1)


verify(h(1)*j(w)-h(w)*j(1),w**4*(w-1)*(w+1)*(w**2-3*w+1)/(20*(2*w-1)*g))
verify(j(x)*I(h)-h(x)*I(j),
       x**2*(x-w)*(x-1)*(g*x+w*(w+1))**2/(10*(w-2)*(2*w-1)*g))

print("EXACT: cross, projective third solve, exceptional ratio and fourth double-root identities")
