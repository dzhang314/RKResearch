"""Exact primitive and nodal identities for the receiving-midpoint R5 exit."""
from itertools import combinations
from sympy import *

Y,a,b,th=symbols('Y a b th')
R=symbols('R')
int_a_q=a**2*(a*a/4-(1+R)*a/3+R/2)
int_a_p=a*a*(R+(1-2*R)*a/3)
assert expand(int_a_q-int_a_p/2-a**3*(a-2)/4)==0
assert factor(int_a_q.subs(R,2))==a**2*(a-2)**2/4
assert factor(int_a_q.subs(R,Rational(3,2)))==a**2*(3*a**2-10*a+9)/12
print('regular primitive reduction and exceptional first primitive: exact')
r=Rational(3,2)
Pr=lambda p: Poly(p,Y).integrate().as_expr()
Iy=lambda p,y: Pr(p).subs(Y,y)
pint=lambda p: Iy(p,1)-Iy(p,0)
h=(Y-1)*(Y-Rational(1,2))*(Y-r)
u=symbols('u:4')
Q=Y**5+th*Y**4+sum(v*Y**k for k,v in enumerate(u))
lin=solve([pint(h*Q*Y**k) for k in range(4)],u)
assert len(lin)==4
Q=expand(Q.subs(lin));Q0=Q.subs(th,0);Q1=Q.diff(th)
print('nodal family Q0:',factor(Q0))
print('nodal family Q1:',factor(Q1))
assert Poly(Q0,Y).gcd(Poly(Q1,Y)).monic().as_expr()==1
P=h*Q
U=Poly(P,Y)
DA=expand(sum(coef*sum(Y**j/Rational(k-j) for j in range(k))
                for (k,),coef in U.terms()))
D=expand(Y*DA)
# A_P(t) = int (P(Y)-P(t))/(Y-t); this expression evaluated at Y=t.
assert expand(D/Y-DA)==0
f0=Y*(Y-r)
f1=f0*(Y-a)
I=[[(expand(Iy(k,x))) for x in (a,b)]for k in (f1,f1*Y)]
RR=factor(I[0][0]*I[1][1]-I[1][0]*I[0][1])
print('first-pair determinant:',RR)

# Whenever a=r, all three observations vanish there. Use both full
# primitive ratio determinants on f0, Y f0, Y^2 f0.
hd=[expand(Iy(Y**k*f0,r)*Iy(f0,b)-Iy(f0,r)*Iy(Y**k*f0,b)) for k in (1,2)]
ga=gcd(Poly(hd[0],b,domain=QQ),Poly(hd[1],b,domain=QQ)).monic()
print('a=r shared primitive ratio gcd:',factor(ga.as_expr()))
def sat(g,guard):
    if isinstance(g,Expr):
        g=Poly(g,a,domain=QQ)
    q=Poly(guard,g.gens[0],domain=QQ)
    while True:
        h0=g.gcd(q)
        if h0.degree()<=0:return g.monic()
        g=g.exquo(h0)
assert sat(ga,b*(b-r)).as_expr()==1
# For a not r, eliminate the one scalar mesh parameter via Q(a)=0.
A=Q1.subs(Y,a);B=Q0.subs(Y,a)
N=expand(A*Q0.subs(Y,b)-B*Q1.subs(Y,b))
assert rem(Poly(N,b),Poly(b-a,b)).is_zero
N=cancel(N/(b-a)).expand()
Pdet=Poly(RR,b)
# Only b=0 and b=a are stripped from determinant and second mesh,
# before the separate r case (the h factor is not deleted from b other ways).
def satB(eq,den):
    E=Poly(eq,b,domain=QQ.frac_field(a))
    H=Poly(den,b,domain=QQ.frac_field(a))
    while True:
        J=E.gcd(H)
        if J.degree()<=0:return cancel(E.as_expr()).as_numer_denom()[0].expand()
        E=E.exquo(J)
G=satB(RR,b*(b-a))
Db0=lambda x: expand(A*D.subs({Y:x,th:0})-B*D.diff(th).subs(Y,x))
law=[expand(Db0(b)*v-Db0(a)*u)for u,v in I]
guards=a*(a-1)*(2*a-1)*(2*a-3)*A # first observed scalar active labels and nonzero mesh pivot
print('b=r zero test', factor(G.subs(b,r)))
gr=Poly(G.subs(b,r),a,domain=QQ)
for f in law:gr=gr.gcd(Poly(f.subs(b,r),a,domain=QQ))
print('b=r shared polynomial (guard-saturated):',factor(sat(gr,guards).as_expr()))
assert sat(gr,guards).as_expr()==1

print('distinct-active pair mesh/primitive resultant...',flush=True)
Rs=Poly(resultant(N,G,b),a,domain=QQ)
print('first resultant degrees',Rs.degree(),[(f.degree(),m)for f,m in factor_list(Rs)[1]],flush=True)
Rs=sat(Rs,guards)
print('first resultant remaining degrees',[(f.degree(),m)for f,m in factor_list(Rs)[1]],flush=True)
assert [(f.degree(),m)for f,m in factor_list(Rs)[1]]==[(8,1)]
# Test in each surviving field rather than taking unrelated b witnesses.
from sympy.polys.domains import QQ as QQd
from sympy import AlgebraicNumber, CRootOf
def lift(g,K,phi):
    return Poly.from_list([K(c) for c in Poly(g,b).all_coeffs()],b,domain=phi)
for L,_ in factor_list(Rs)[1]:
    mod=L.monic(); d=mod.degree()
    if d==1:
        av=-mod.nth(0);A0=QQd
        K=lambda x:A0.convert(expand(x).subs(a,av))
    else:
        # AlgebraicNumber constructor does not compute the large root analytically.
        av=CRootOf(mod,0)
        A0=QQd.algebraic_field(AlgebraicNumber((mod,av)))
        K=lambda x:A0.new(rem(Poly(x,a,domain=QQ),mod).all_coeffs())
    gn=lift(N,K,A0).gcd(lift(G,K,A0))
    pre=gn.degree()
    no=lift(b*(b-a)*(b-1)*(2*b-1)*(2*b-3),K,A0)
    while gn.degree()>0:
        g0=gn.gcd(no)
        if g0.degree()<=0:break
        gn=gn.exquo(g0)
    surv=gn.degree()
    for L0 in law:gn=gn.gcd(lift(L0,K,A0))
    print('fiber',d,pre,surv,gn.degree(),flush=True)
    assert (d,pre,surv)==(8,1,1)
    assert gn.degree()==0
