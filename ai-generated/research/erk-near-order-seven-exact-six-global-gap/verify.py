#!/usr/bin/env python3
"""Exact arithmetic for the automatic-D1 and exact-six global seventh-order gap."""
import sympy as S
from math import factorial, prod
Q = S.Rational

leaf = ()
def ext(t, n=1):
    for _ in range(n):
        t = (t,)
    return t
def order(t):
    return 1 + sum(map(order, t))
def fac(t):
    return order(t) * prod(map(fac, t))
def wt(t):
    return Q(1, fac(t))
def addleaves(t, n=1):
    return t + (leaf,) * n
c = ext(leaf)
c2 = addleaves(c)
d = ext(c)
e = ext(d)
Ae = ext(e)
u, v, k, w, x, B, U, a, p, chi = S.symbols("u v k w x B U a p chi")
a0 = 2-(p-1)*u-U

def check(lhs, rhs):
    assert S.simplify(lhs-rhs) == 0, (lhs, rhs)

# Effective leading-five row: extension p-5 times, grade at most p.
def beta(t):
    n = order(t)
    assert n <= 5
    return Q(factorial(n), fac(t))*prod(p-i for i in range(5-n))
check(beta(ext(d)),p)
check(beta(ext(c2)),2*p)
check(beta(d),p*(p-1))
check(beta(ext(c2,2)),2)
check(beta(ext(d,2)),1)
check(beta(addleaves(e)),4)
check(beta(ext(addleaves(d))),3)
check(beta(ext(addleaves(c,2))),6)
# Support-compatible cubic mask and d-weighted linear mask.
check(beta(ext(addleaves(c,2)))-(u+v)*beta(ext(c2))+u*v*beta(ext(c)),
      6-2*p*(u+v)+p*(p-1)*u*v)
check(beta(ext(addleaves(d)))-v*beta(ext(d)),3-p*v)

P = [(S.S.One,c2),(-u,c),(-a0,d)]
def PW(f,weight=wt):
    return S.expand(sum(s*weight(f(t)) for s,t in P))

# Determinant giving automatic D1 at all p>=6. Every entry computed from
# exact order conditions; first row comes from support, not from moments.
G = S.Matrix([[chi,p*U,0],
              [wt(e),PW(lambda t:t),PW(ext)],
              [wt(addleaves(e)),PW(addleaves),PW(lambda t: addleaves(ext(t)))]])
G0 = S.Matrix([[chi,p*U,0],
               [Q(1,24),(U+(p-4)*u)/6,(U+(p-5)*u)/24],
               [Q(1,30),(3*U+(3*p-11)*u)/24,(4*U+(4*p-19)*u)/120]])
assert all(S.simplify(q)==0 for q in G-G0)
f = S.expand(G.det()*2880)
check(f, chi*U**2+((2*p-10)*chi-p)*U*u+(p*p-10*p+29)*chi*u*u)
check(S.discriminant(f,U),u*u*(p*p-4*p*(p-5)*chi-16*chi*chi))
r0 = p/8*(S.sqrt((p-5)**2+4)-(p-5))
check(16*r0*r0+4*p*(p-5)*r0-p*p,0)
check((16+4*p*(p-5)-p*p).subs(p,6),4)
h = S.Symbol("h",nonnegative=True)
assert S.Poly((16+4*p*(p-5)-p*p).subs(p,h+6),h).all_coeffs()==[3,16,4]
print("Exact general D(1) matrix, determinant, discriminant, and threshold <1 pass.")

# p=7 projected matrix: all exact evaluations have grade <=6.
H = S.Matrix([[chi,7*U,0],
              [wt(ext(e)),PW(ext).subs(p,7),
               PW(lambda t: ext(t,2)).subs(p,7)],
              [wt(ext(addleaves(e))),PW(lambda t:ext(addleaves(t))).subs(p,7),
               PW(lambda t:ext(addleaves(ext(t)))).subs(p,7)]])
H0 = S.Matrix([[chi,7*U,0],
               [Q(1,120),(U+2*u)/24,(U+u)/120],
               [Q(1,180),(3*U+8*u)/120,(2*U+3*u)/360]])
assert all(S.simplify(z)==0 for z in H-H0)
check(H.det()*43200,chi*U**2+(2*chi-7)*U*u+6*chi*u*u)
check((H.det()*43200).subs(chi,1),(U-2*u)*(U-3*u))
lam=(2*U+3*u)/(3*(U+u))
gam=(lam/120-Q(1,180))/chi
check((S.Matrix([[gam,-lam,1]])*H)[0],0)
check((S.Matrix([[gam,-lam,1]])*H)[2],0)
check(PW(lambda t:ext(addleaves(t))).subs(p,7),(3*U+8*u)/120)
check(PW(lambda t:ext(addleaves(t,2))).subs(p,7),(U+3*u)/60)
check(wt(ext(addleaves(d,2))),Q(1,60))
check(wt(ext(addleaves(d))),Q(1,40))
check(wt(ext(d)),Q(1,24))
check(PW(lambda t:t,beta).subs(p,7),42*(U+u))
check(PW(addleaves,beta).subs(p,7),21*(U+2*u))
check(wt(ext(Ae)),Q(1,720))
check(wt(ext(addleaves(Ae))),Q(1,1008))
check(wt(addleaves(ext(Ae))),Q(1,840))
check(wt(Ae),Q(1,120))
check(wt(addleaves(Ae,2)),Q(1,168))
print("Exact projected determinant, D(2) and annihilator pairings pass.")

# The two limit types. No numerical approximation used.
t=S.Symbol('t')
check(S.integrate(t**3*(t-1)**3,(t,0,1)),-Q(1,140))
head = S.integrate(t*t*(t-k)*(t-1)**3,(t,0,1))/k
check(head,Q(1,60)-1/(140*k))
for R,lam0,gam0,k0,head0,q40,ell40,sigma0 in [
    (2,Q(7,9),Q(1,1080),Q(4,7),Q(1,240),Q(44,147),-Q(343,25920),-11),
    (3,Q(3,4),Q(1,1440),Q(3,7),Q(0),Q(6,49),-Q(3773,103680),-Q(18,11)),
]:
    sub={U:R*u,chi:1}
    check(lam.subs(sub),lam0)
    check(gam.subs(sub),gam0)
    check(gam0*7*k0*R+Q(R+3,60)-lam0*(3*R+8)/120,0)
    vexpr=gam0*(3-7*v)+Q(1,60)-v/40-lam0*(Q(1,40)-v/24)
    check(vexpr,v*(Q(1,1080) if R==2 else Q(1,720)))
    check(7*w+3*((R+2)-2*w*(R+1))/R,(6-2*w) if R==2 else (5-w))
    assert Q(1,1008)-lam0/720 != 0
    B0=6/k0**3
    b40=1/(140*k0**3*(1-k0)**3)
    check(head.subs(k,k0),head0)
    check(Q(6+R,2)*k0**2-k0-7*R/B0,q40)
    check(gam0*B0+b40*(1-k0)*(k0-lam0),ell40)
    check(b40*q40/ell40,sigma0)
    mid=b40*(1-k0)*q40*q40
    assert mid>0
    print(f"R={R}: k={k0}, head={head0}, b4={b40}, q4/u={q40}, ell4={ell40}, sigma/u={sigma0}, total square limit={head0+mid}>0.")

# Tree factorial checks for exact D1/D2 and b_i q_i over all trees through 4.
trees={1:[leaf]}
def forest(n,m=1):
    if n==0:
        yield ()
        return
    for sz in range(m,n+1):
        for tr in trees[sz]:
            for rest in forest(n-sz,sz):
                if all(order(r)!=sz or repr(r)>=repr(tr) for r in rest):
                    yield (tr,)+rest
for n in range(2,5):
    trees[n]=list(dict.fromkeys(forest(n-1)))
assert [len(trees[n]) for n in range(1,5)]==[1,1,2,4]
for n in range(1,5):
    for T in trees[n]:
        check(wt(ext(T))-wt(T)+wt(addleaves(T)),0)
        check(wt(addleaves(ext(T)))-(wt(T)-wt(addleaves(T,2)))/2,0)
        check(2*wt(T+d)-wt(T+c2),0)
q2=[(4,d+d),(-4,d+c2),(1,c2+c2)]
check(sum(s*wt(T)for s,T in q2),0)
check(sum(s*wt(addleaves(T))for s,T in q2),0)
print("Exact D(1), D(2), and square-row annihilation targets pass on all trees through order four.")

# Repeated-node cluster quotient example: G=(t-k)(t-1)^3 and Q=t^3.
# Inverse multiplication on quotient is nonsingular at even exactly
# repeated clocks; for f=t^2+O(t^3), remainder is t^2/k.
G0=(t-k)*(t-1)**3
T=S.Matrix(3,3,lambda i,j:S.Poly(S.rem(G0*t**j,t**3,t),t).coeff_monomial(t**i))
check(T.det(),k**3)
assert all(S.simplify(z)==0 for z in T.inv()*S.Matrix([0,0,1])-S.Matrix([0,0,1/k]))
print("Nonseparated within-cluster Hermite remainder at the limiting triple passes.")

# Independent symbolic leading-five support replay. No moment substitutions
# needed: these equalities hold for arbitrary strictly triangular A and beta.
AA=S.zeros(5)
for i in range(5):
    for j in range(i):
        AA[i,j]=S.Symbol(f"a{i+1}{j+1}")
bb=S.Matrix(1,5,lambda i,j:S.Symbol(f"beta{j+1}"))
cc=AA*S.ones(5,1)
CC=S.diag(*cc)
dd=AA*cc
ee=AA*dd
u0,v0,k0,w0=cc[1:]
B0=bb[4]*AA[4,3]
chi0=(bb*AA*AA*dd)[0]
mu0=(bb*AA*dd)[0]
F=cc.multiply_elementwise(cc)-u0*cc
PP=F-a*dd
check(chi0,B0*AA[3,2]*dd[2])
check(B0*ee[3],chi0)
check((bb*AA*AA*PP)[0],B0*AA[3,2]*PP[2])
# B P4 requires first-three-zero P. Preserve its precise correction term.
check((bb*AA*PP)[0]-B0*PP[3],(bb*AA)[2]*PP[2])
check((bb*AA*(CC-u0*S.eye(5))*(CC-v0*S.eye(5))*cc)[0],B0*k0*(k0-u0)*(k0-v0))
check((bb*AA*(CC-v0*S.eye(5))*dd)[0],B0*dd[3]*(k0-v0))
check((bb*(CC-w0*S.eye(5))*ee)[0],(k0-w0)*bb[3]*ee[3])
check((bb*(CC-w0*S.eye(5))*PP)[0]-(k0-w0)*bb[3]*PP[3],(v0-w0)*bb[2]*PP[2])
print("Independent exact leading-five support identities pass.")
