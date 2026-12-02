#!/usr/bin/env python3
"""Exact rational and integer replay of the five-dormant fraction-free reduction."""
from functools import reduce
from math import gcd, lcm
import sympy as s

X, x, y, u, v = s.symbols("X x y u v")
Q = s.Rational
R2 = X**2-Q(6,5)*x*X+Q(3,10)*x**2
R3 = X**3-Q(12,7)*x*X**2+Q(6,7)*x**2*X-Q(4,35)*x**3+u*R2
def fw(P,k):
    return s.expand(sum(c*x**(j+k+1)/Q(j+k+1) for (j,),c in s.Poly(P,X).terms()))
def bw(P,k):
    return s.expand(sum(c*sum(y**i for i in range(j+k+1))/Q(j+k+1)
                        for (j,),c in s.Poly(P,X).terms()))
def moments(P):
    R=s.Poly(X*(X-x)*(X-y)*P,X)
    return [s.expand(sum(c/Q(j+k+1) for (j,),c in R.terms())) for k in range(6)]
def H(m,r):
    return s.expand(m[0]*(m[2]*m[r+2]-m[3]*m[r+1])
                    -m[1]*(m[1]*m[r+2]-m[3]*m[r])
                    +m[2]*(m[1]*m[r+1]-m[2]*m[r]))
def bezout(a,b,z):
    P,Q2=[s.Poly(p,z,domain=s.QQ) for p in (a,b)]
    U,V,G=s.gcdex(P,Q2)
    assert G==s.Poly(1,z,domain=s.QQ) and U*P+V*Q2==G

for R in (R2,R3):
    for k in (1,2):
        assert fw(R,k)==0
A0,A1=30*bw(R2,0),20*bw(R2,1)
B0,B1=420*bw(R3,0),140*bw(R3,1)
L=14*(5*(y+1)-6*x)
N=-60*x**2+120*x*(y+1)-21*(3*y**2+4*y+3)
F=5*y**4+(20-24*x)*y**3+(47*x**2-96*x+50)*y**2+(-40*x**3+116*x**2-96*x+20)*y+12*x**4-40*x**3+47*x**2-24*x+5
assert s.expand(3*A1-(y+1)*A0-(y-1)**2*(5*(y+1)-6*x))==0
assert s.expand(6*B1-(y+1)*B0-(y-1)**2*(L*u-N))==0
assert s.expand(s.diff(B0,u)*N+B0.subs(u,0)*L+294*F)==0
assert B0.diff(u)==14*A0 and B1.diff(u)==7*A1
print("Exact two-mark normalization and three cleared backward identities passed.")

line=Q(5,6)*(y+1)
E2=y**2-6*y+1
E3=y**2-7*y+1
assert s.expand(A0.subs(x,line)-Q(5,4)*E2)==0
assert s.expand(N.subs(x,line)+Q(14,3)*E3)==0
assert s.rem(B0.subs(x,line),E3,y).expand()==Q(35,2)*y*u+80*y-10
m2=[s.rem(m.subs(x,line),E2,y) for m in moments(R2)]
H2=s.rem(H(m2,2),E2,y)
assert H2==(7645573417490*y-1311773014203)/Q(432081216000)
bezout(H2,E2,y)

m3= moments(R3)
a,b=Q(35,2)*y,80*y-10
ms=[s.rem((a*m.subs(u,0)-b*m.diff(u)).subs(x,line),E3,y) for m in m3]
H3=s.rem(H(ms,2),E3,y)
assert H3==(1788438722037906377-12258141361237087133*y)/Q(262766592)
bezout(H3,E3,y)
print("Quadratic case and cubic zero slope: one linear Hankel residue, exact coprimality in each case.")

FV=s.expand(125*F.subs(y,v/5))
assert s.Poly(FV,v).LC()==1
temp=[s.Poly((L*m.subs(u,0)+N*m.diff(u)).subs(y,v/5).expand(),v,x,domain=s.QQ) for m in m3]
D=lcm(*(int(c.q) for p in temp for c in p.coeffs()))
assert D==4950000
mm=[s.Poly(p.as_expr()*D,v,x,domain=s.ZZ).as_expr() for p in temp]
G=[s.Poly(s.rem(H(mm,j),FV,v),v,x,domain=s.ZZ).as_expr() for j in (2,3)]
assert [(s.degree(g,v),s.degree(g,x),len(s.Poly(g,v,x).terms())) for g in G]==[(3,18,70)]*2

def quotient_norm(F0,g):
    columns=[s.Poly(s.rem(v**i*g,F0,v),v) for i in range(4)]
    return s.Poly(s.Matrix([[f.nth(j) for f in columns] for j in range(4)]).det(method="domain-ge"),x,domain=s.ZZ)

E=4*x**2-30*x+25
Q0,Q1=[],[]
qs=[]
for p in G:
    R=quotient_norm(FV,p)
    assert R==s.Poly(s.resultant(FV,p,v),x,domain=s.ZZ) and R.degree()==72
    c,r=R.primitive()
    h=r.exquo(s.Poly(E**3,x,domain=s.ZZ))
    assert c and h.degree()==66 and R==c*h*s.Poly(E**3,x,domain=s.ZZ)
    qs.append(h)
assert qs[0].gcd(qs[1])==s.Poly(1,x,domain=s.ZZ)
mods=[s.Poly(p.as_expr(),x,modulus=13) for p in qs]
assert [p.degree() for p in mods]==[66,66] and mods[0].gcd(mods[1]).degree()==0

def exact_zz_bezout(P,Q1):
    z=s.Poly(0,x,domain=s.ZZ)
    i=s.Poly(1,x,domain=s.ZZ)
    left,right=(P,i,z,1),(Q1,z,i,1)
    while True:
        f,a,b,d=left
        g,c,e,t=right
        if g.degree()==0:
            k=t*int(g.LC())
            assert k and c*P+e*Q1==k
            return len(str(abs(k))),c.degree(),e.degree()
        div,r=s.pdiv(f,g)
        factor=int(g.LC())**(f.degree()-g.degree()+1)
        assert factor*f==div*g+r and not r.is_zero
        cont,r=r.primitive()
        ld=lcm(d,t)
        A=(ld//d)*factor*a-(ld//t)*div*c
        B=(ld//d)*factor*b-(ld//t)*div*e
        dd=ld*int(cont)
        d0=gcd(dd,*(int(q) for q in A.coeffs()+B.coeffs()))
        left,right=right,(r,A.exquo_ground(d0),B.exquo_ground(d0),dd//d0)
receipt=exact_zz_bezout(*qs)
print("Monic degree-four norm projections: 72/72, deflations 66/66, integer Bézout digits and degrees",receipt)

alpha=(15+5*s.sqrt(5))/4
def in_quadratic_field(p):
    return s.Poly(s.rem(p,E,x).subs(x,alpha),v,extension=s.sqrt(5))
P0,P1=map(in_quadratic_field,(FV,G[0]))
U,V,J=s.gcdex(P0,P1)
assert s.expand(J.as_expr()-(v+5-6*alpha))==0
def rational_coeffs(p):
    return s.Poly(p.as_expr().subs(s.sqrt(5),(4*x-15)/5).expand(),x,v,domain=s.QQ).as_expr()
A,B=rational_coeffs(U),rational_coeffs(V)
assert s.rem(s.expand(A*FV+B*G[0]-(v+5-6*x)),E,x)==0
assert (len(s.Poly(A,x,v).terms()),len(s.Poly(B,x,v).terms()))==(4,6)
print("Exceptional x: exact rational Bézout gives v+5-6x, hence zero parameter slope.")
