"""Ordinary aggregate rank and affine-leader two-pre-fourth exceptional guards."""
import sympy as S
from fractions import Fraction
X,z,a,t,u,v=S.symbols('X z a t u v')
J4=lambda t:42*t**4-84*t**3+56*t*t-14*t+1
J5=lambda t:(2*t-1)*(66*t**4-132*t**3+84*t*t-18*t+1)
H,rest=S.div(J5(z*X)*J4(z)-J4(z*X)*J5(z),X-1,X)
assert rest==0
Syr,rest=S.div(H,X-a,X)
Q=S.Poly(Syr,X); L=Q.LC()
assert S.expand(rest-H.subs(X,a))==0
common=[Q.nth(i) for i in [2,1,0]]
S0=X**3+t*X**2+u*X+v
H1=J4(z)
IR=X**4/5+t*X**3/4+u*X**2/3+v*X/2
JR=X**5/6+t*X**4/5+u*X**3/4+v*X**2/3
U1=(IR-JR).subs(X,1)
def rem(x):return S.Poly(S.rem(x,S0,X),X)
I=rem(IR); XI=rem(X*I.as_expr()); J=rem(JR); H4=rem(J4(z*X))
def D(*polys):
    return S.factor(S.Matrix([[q.nth(i) for q in polys] for i in range(3)]).det(method='domain-ge'))
def clear_on_complement(P):
    P=S.Poly(P,t,u,v,domain=S.QQ[z]); nd=P.total_degree()
    return S.Poly(S.expand(sum(e*L**(nd-sum(m))*S.prod(a0**n for a0,n in zip(common,m)) for m,e in P.terms())),a,z,domain=S.QQ)
def strip_live(P):
    ff=P.factor_list()[1]
    fixed=[S.Poly(j,a,z,domain=S.QQ).monic() for j in [z,J4(z)]]
    out=S.Poly(1,a,z,domain=S.QQ)
    for q,k in ff:
        if q.monic() not in fixed:out*=q**k
    return out
quart=strip_live(S.Poly(H.subs(X,a),a,z,domain=S.QQ))
def project(P,tag):
    P=strip_live(clear_on_complement(P))
    print('row',tag,'bidegrees',P.degree(a),P.degree(z),flush=True)
    p0=S.Poly(S.resultant(P.as_expr(),quart.as_expr(),a),z,domain=S.QQ)
    print(tag,'projection:',p0.degree(),[(p.degree(),m) for p,m in p0.factor_list()[1]],flush=True)
    return p0
phi=9*t*t*v-t*u*u-18*u*v
assert S.expand(21600*D(I,XI,J)-v*v*phi)==0
r0=project(phi,'singular pure primitive')
r1=project(D(I,XI,H4),'singular ordinary mark')
g=r0.gcd(r1)
assert g.monic()==S.Poly(z**20*J4(z)**8,z,domain=S.QQ).monic()
print('Singular 3x3 calibration excluded: exact gcd z^20 J4^8.',flush=True)
# If U(1)=1, forcing epsilon H(1)=I^2R0(1) gives a collinearity.
a0=rem((X-1)*I.as_expr())
b0=rem(H1*(JR-IR)+U1*J4(z*X))
for i,j in [(0,1),(0,2)]:
    rc=project(a0.nth(i)*b0.nth(j)-a0.nth(j)*b0.nth(i),f'affine loss minor {i},{j}')
    if i==0 and j==1:g=rc
    else:g=g.gcd(rc)
Jcontact=66*z**4-120*z**3+72*z**2-16*z+1
assert S.expand(J5(z)-J4(z)-2*(z-1)*Jcontact)==0
assert g.monic()==S.Poly(z**40*J4(z)**16*Jcontact**2,z,domain=S.QQ).monic()
print('Affine U(1)=1 excluded: exact gcd z^40 J4^16 times the forbidden origin-contact quartic squared.')
