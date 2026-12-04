#!/usr/bin/env python3
"""Exact real dispatcher for the first three honest exterior F5 rank-two rows.

Requires SymPy. No numerical solve or optional interval package is used.
The accompanying proof derives the input equations from original rooted profiles.
"""
from sympy import (
    Rational as QQ, QQ as Rat, Poly, Add, cancel, degree, div, expand,
    factor, factor_list, gcd, integrate, invert, rem, resultant, subresultants,
    symbols,
)

T,b,x,y,C = symbols("T b x y C")
def K(t): return t*(t-1)
def Q(t): return K(t)**2
def dQ(t): return 2*K(t)*(2*t-1)
def J_K(t): return -t**3/3+t*t/2-QQ(1,6)
def k5(t): return (2*t-1)*(66*t**4-132*t**3+84*t*t-18*t+1)
def n(f): return factor(f).as_numer_denom()[0]
def primitive(f,*vs): return Poly(f,*vs,domain=Rat).monic().as_expr()
def facset(f,*vs):
    return {primitive(a,*vs):m for a,m in factor_list(f)[1]}
def same_factors(f, expected, *vs):
    a=facset(f,*vs); z={primitive(g,*vs):m for g,m in expected}
    assert a==z,(a,z)
def big(f,*vs): return max(factor_list(f)[1],key=lambda q:Poly(q[0],*vs).total_degree())[0]
def J(g):
    A=integrate(g,T)
    return lambda u:A.subs(T,1)-A.subs(T,u)

def first_two(X):
    cb=Q(b); w=(b-X)*Q(X)/Q(b)
    cx=factor(Q(X)+dQ(b)*w)
    rb=-J_K(b)/cb; rx=(w*K(b)-J_K(X))/cx
    al=factor((rb-rx)*b*X/(X-b))
    be=factor(rb-al/b)
    kap=(5*(b+X)-3)/4
    mu=(5*(b+X)-3)/2-5*b*X
    return cb,cx,al,be,kap,mu

def gate_parts(g,X,cb,cx,al):
    # G_g = A_g*C_y+B_g is necessary even at C_y=0.
    I=J(g)
    A=I(b)/(cb*(b-X)*(b-y))+I(X)/(cx*(X-b)*(X-y))+6*al*I(0)/(-b*X*y)
    B=I(y)/((y-b)*(y-X))
    return factor(A),factor(B)

def BL_parts(X,cb,cx,al,be):
    W=J_K(y)+(be+al/y)*C
    l=((4*X-2)*W+Q(y)-C)/(4*(X-b)); r=W-l
    f=expand(cb*l/K(b)+cx*r/K(X)+(y-b)*C*Q(X)/cx)
    return factor(f.coeff(C)),factor(f.subs(C,0))

def fiber_gcd(f,g,mod):
    # Euclidean gcd in (QQ[b]/mod)[x], including zero specializations.
    B=Rat.poly_ring(b); F=B.from_sympy(mod)
    def co(q): return [B.from_sympy(w)%F for w in reversed(Poly(q,x).all_coeffs())]
    def trim(q):
        while q and q[-1]==B.zero:q.pop()
        return q
    def inv(q): return B.from_sympy(invert(B.to_sympy(q),mod,b))
    def remainder(q,r):
        v=inv(r[-1])
        while len(q)>=len(r):
            c=(q[-1]*v)%F; k=len(q)-len(r)
            for j,w in enumerate(r):q[k+j]=(q[k+j]-c*w)%F
            trim(q)
        return q
    f,g=trim(co(f)),trim(co(g))
    while g:f,g=g,remainder(f,g)
    if not f:return QQ(0)
    z=inv(f[-1])
    return Add(*[B.to_sympy((w*z)%F)*x**j for j,w in enumerate(f)]).expand()
def assert_zero_mod(f,m):
    assert rem(Poly(f,b,domain=Rat),Poly(m,b,domain=Rat)).is_zero

cb,cx,al,be,kap,mu=first_two(x)
D=factor(b-kap-mu*(be+al/y))
N=factor((y-kap)*Q(y)+mu*J_K(y))
G1=T**2*(T-1)*(T-b)*(T-x)
A1,B1=gate_parts(G1,x,cb,cx,al)
A3,B3=BL_parts(x,cb,cx,al,be)
Cxn=n(cx)
mu0=10*b*x-5*b-5*x+3
assert cancel(mu+mu0/2)==0
j2=b*b+2*b-2
c2=5*b*b+4*b-4
E=j2*x-b*(2*b-1)

# Nonzero mu and D. The multiplied gate has no additional factor at C_y=0.
F1=big(n(A1*N/D+B1),b,x,y)
F3=big(n(A3*N/D+B3),b,x,y)
assert (degree(F1,y),degree(F3,y))==(2,2)
same_factors(n(A1*N/D+B1),[(F1,1),(y,1),(y-1,2)],b,x,y)
same_factors(n(A3*N/D+B3),[(F3,1),(y,1),(y-1,2),(y-b,1),(y-x,1)],b,x,y)
R13=resultant(F1,F3,y)
H=big(R13,b,x)
assert (Poly(H,b,x).total_degree(),degree(H,x))==(8,4)
same_factors(R13,[(b,2),(x,1),(x-b,1),(b-1,1),(x-1,1),(mu0,2),(E,1),(H,1)],b,x)
# First subresultant is an exact eliminant; use both its coefficients on all fibres.
p1=[p for p in subresultants(F1,F3,y) if degree(p,y)==1][0]
ell,ell0=expand(p1).coeff(y),p1.subs(y,0)
assert gcd(j2,b*(2*b-1))==1
xe=b*(2*b-1)/j2
pf=n(p1.subs(x,xe))
cub=5*b**3-9*b*b+7*b-2
pf_guard=[(b,6),(b-1,2),(c2,1),(cub,1),(j2*y-b*(2*b-1),1)]
same_factors(pf,pf_guard,b,y)
assert_zero_mod(n(cx.subs(x,xe)),c2)
assert_zero_mod(n(mu.subs(x,xe)),cub)
print("E branch: exceptional denominator coprime; only forbidden label or a named pivot drop")

Dn=n(y*D)
Dn1,Dn0=expand(Dn).coeff(y),Dn.subs(y,0)
# Literal polynomial division over QQ[b,x], not only over QQ(b)[x].
assert div(ell*Dn0-ell0*Dn1,H,b,x)[1]==0
same_factors(resultant(H,ell,x),[(b,21),(b-1,9),(2*b-1,2),(3*b+2,1),(5*b-3,3),(5*b-2,3),(j2,2),(c2,3)],b)
guardfib=[
    (2*b-1,QQ(1)),(3*b+2,x-1),(5*b-3,x),(5*b-2,x-1),
    (j2,QQ(1)),(c2,x-(5*b-4)/6),
]
for f,e in guardfib:
    assert expand(fiber_gcd(fiber_gcd(H,ell,f),ell0,f)-e)==0
assert_zero_mod(Cxn.subs(x,(5*b-4)/6),c2)
print("H branch, D nonzero: exact ideal identity and all six coefficient-drop fibres")

# Nonzero mu and D identically zero in the third row.
# The derived numerator of yd is nonzero, so this formula adds no new case at a zero denominator.
yd=factor(mu*al/(b-kap-mu*be))
Nyd=n(N.subs(y,yd))
Fy1=-20*b**3*x-5*b**3+20*b*b*x*x-7*b*b*x+8*b*b+10*b*x*x+b*x-3*b-10*x*x+6*x
Fyb=-3*b*b+5*b*x-4*b+5*x-3
Fyx=-5*b*x-5*b+3*x*x+4*x+3
same_factors(Nyd,[(x-1,3),(mu0,1),(Fy1,2),(Fyb,1),(Fyx,1),(H,1)],b,x)
assert div(n(yd-1),Fy1,b,x)[1]==0
assert div(n(yd-b),Fyb,b,x)[1]==0
assert div(n(yd-x),Fyx,b,x)[1]==0
# Consistency determinant without ever substituting for C_y.
Z=n(factor(A1*B3-A3*B1).subs(y,yd))
Z0=big(Z,b,x)
assert (Poly(Z0,b,x).total_degree(),degree(Z0,x))==(19,10)
same_factors(Z,[(x-1,3),(Fy1,2),(Z0,1)],b,x)
RF=resultant(H,Z0,x)
same_factors(RF,[(3*b+2,2),(b+1,3),(5*b-2,4),(2*b-1,5),(2*b+3,7),(5*b-3,10),(b-1,13),(b,41),(j2,1),(c2,7)],b)
for f,e in guardfib[:-1]+[(b+1,1),(2*b+3,x+QQ(3,2))]:
    assert expand(fiber_gcd(H,Z0,f)-e)==0
assert fiber_gcd(H,Z0,c2)==expand(rem((x-(5*b-4)/6)**3,c2,b))
print("H branch, D zero: direct C_y determinant and all eight b fibres")

# Genuinely zero mu. x is determined only after checking b=1/2 is impossible.
assert mu.subs(b,QQ(1,2))==QQ(-1,4)
xs=(5*b-3)/(10*b-5)
cs,ds,aa,bb,ks,ms=first_two(xs)
assert factor(ms)==0
assert cancel((b-ks)+b*(b-1)/(2*(2*b-1)))==0
Cy=factor((y-ks)*Q(y)/(b-ks))
V1=G1.subs(x,xs)
ea,eb=gate_parts(V1,xs,cs,ds,aa)
G1s=factor(ea*Cy+eb)
G1p=big(n(G1s),b,y)
same_factors(n(G1s),[(G1p,1),(y-1,2)],b,y)
ea,eb=BL_parts(xs,cs,ds,aa,bb)
BLs=factor(ea*Cy+eb)
same_factors(n(BLs),[(G1p,1),(y-1,2),(y-b,1),(10*b*y-5*b-5*y+3,1)],b,y)
r0=6*aa
u=(K(b)*k5(b)/cs-r0)/b; v=(K(xs)*k5(xs)/ds-r0)/xs
r2=factor((v-u)/(xs-b)); r1=factor(u-b*r2)
F2s=factor((r0+y*r1+y*y*r2)*Cy-K(y)*k5(y))
F2p=big(n(F2s),b,y)
same_factors(n(F2s),[(F2p,1),(y,1),(y-1,1),(y-b,1),(10*b*y-5*b-5*y+3,1)],b,y)
assert (degree(G1p,y),degree(F2p,y))==(2,3)
R12=resultant(G1p,F2p,y)
F22=big(R12,b)
assert degree(F22,b)==22
same_factors(R12,[(F22,1),(b,3),(b-1,1),(2*b-1,2),(5*b-3,3),(5*b-2,3)],b)

# The remaining cubic input g_eta vanishes at T=1, is 1 at zero, and
# matches 6*U at b,x. Only its derivative in eta=1/(2*a-1) matters for flatness.
def rough_g(e):
    e=QQ(e)
    z0=6*cs*(bb+aa/b-e/2)/(b-1)
    z1=6*ds*(bb+aa/xs-e/2)/(xs-1)
    z2=factor(((z1+1)/xs-(z0+1)/b)/(xs-b))
    z3=factor((z0+1)/b-b*z2)
    return (T-1)*(-1+z3*T+z2*T*T)
def G_mu(g):
    A,B=gate_parts(g,xs,cs,ds,aa)
    return factor(A*Cy+B)
G0=G_mu(rough_g(0))
Gprime=G_mu(rough_g(1)-rough_g(0))
assert cancel(Gprime-(36-72*b)/(b*b-b)*G1s)==0
G0p=big(n(G0),b,y)
same_factors(n(G0),[(G0p,1),(y-1,2)],b,y)
R01=resultant(G0p,G1p,y)
assert gcd(R01,F22)==1

# Additional independent completeness check: exactly six real b roots at the
# intermediate degree-22 step, with a unique y from an invertible subresultant.
boxes=[
    (QQ("-1.5013"),QQ("-1.5011")),(QQ(".2743"),QQ(".2744")),
    (QQ(".3872"),QQ(".3874")),(QQ(".3994"),QQ(".3995")),
    (QQ(".5912"),QQ(".5914")),(QQ(".7190"),QQ(".7191")),
]
F=Poly(F22,b,domain=Rat)
assert F.count_roots()==6
assert all(F.count_roots(l,r)==1 and F.eval(l)*F.eval(r)<0 for l,r in boxes)
lsub=[f for f in subresultants(G1p,F2p,y) if degree(f,y)==1][0]
assert gcd(F22,expand(lsub).coeff(y))==1
print("mu zero: checked b=1/2, six complete real root intervals, unique y, and exact coprime rough gate")
print("All regular first-three rank-two F5 cases excluded; no restriction on the sign of the scores.")
