#!/usr/bin/env python3
"""Exact characteristic-zero elimination of quadratic and cubic ghost models."""
from flint import fmpq_mpoly_ctx, fmpz_mpoly_ctx, fmpq, fmpq_poly, fmpz_poly
from math import factorial, gcd, lcm

Q=fmpq_mpoly_ctx.get(("a","s","w","x"))
a,s,w,x=Q.gens()
Z=fmpz_mpoly_ctx.get(("a","s","w","x"))
aa,ss,ww,xx=Z.gens()
L=(x*(x-1))**8
for _ in range(8):
    L=L.derivative(3)
L/=factorial(8)
F=L.derivative(3)

def at(P,t):
    return P.compose(a,s,w,t)

def moment(P,t):
    result=Q.constant(0)
    for (i,j,k,l),co in P.to_dict().items():
        result += Q.from_dict({(i,j,k,0):co/fmpq(l+1)})*t**(l+1)
    return result

def exact_div(P,Q):
    q,r=divmod(P,Q)
    assert not r
    return q

def proper_remaining(b):
    fa,fb=at(F,a),at(F,b)
    ga,gb=at(L,a),at(L,b)
    return exact_div((b-a)*fa*fb*L-((b-x)*ga*fb+(x-a)*gb*fa)*F,
                     (x-a)*(x-b)*(b-a))

def univariate(P, kind):
    coeff=[0]*(P.total_degree()+1)
    for (i,j,k,l),v in P.to_dict().items():
        assert (j,k,l)==(0,0,0)
        coeff[i]=v
    return kind(coeff)

def primitive(P):
    entries=P.to_dict()
    den=lcm(*(int(v.denominator) for v in entries.values()))
    integers={u:int(v*den) for u,v in entries.items()}
    content=gcd(*integers.values())
    return Z.from_dict({u:v//content for u,v in integers.items()})

J2=10*x*x-12*x+3
J3=35*x**3-60*x**2+30*x-4
assert moment(x*(x-1)*J2,s)==s**2*(s-1)**2*(4*s-3)/2
assert moment(x*(x-1)*J3,s)==s**2*(s-1)**2*(5*s-2)*(7*s-6)/6

b=fmpq(3,4)*a
q=x*(x-1)*(x-fmpq(3,4))*J2
assert moment(q,Q.constant(1))==fmpq(1,60)
assert moment(q,Q.constant(fmpq(3,4)))==fmpq(351,20480)
H1=256*at(F,b)-351*at(F,a)
H2=exact_div(a*at(F,a)*(200*w**6-708*a*w**5+945*a**2*w**4-570*a**3*w**3+135*a**4*w**2)
             -2*a**6*w*at(F,w), a*w*(w-a))
G2=univariate(H2.resultant(at(proper_remaining(b),w),"w"),fmpq_poly)
assert G2.degree()==132 and univariate(H1,fmpq_poly).degree()==7
assert univariate(H1,fmpq_poly).gcd(G2)==1
print("Quadratic model: degrees 7 and 132; exact characteristic-zero gcd 1.",flush=True)

R=3*(4*s-3)*J3-(5*s-2)*(7*s-6)*J2
q=x*(x-1)*(x-s)*R
A=at(F,a); B=s*at(F,a*s); W=w*at(F,a*w)
D1=exact_div(moment(q,s)*A-moment(q,Q.constant(1))*B,s*(s-1))
D2=exact_div(moment(q,w)*A-moment(q,Q.constant(1))*W,w*(w-1))
q*=x-w
D3=exact_div((s-1)*A*B*moment(q,w)-(w-1)*A*W*moment(q,s)
             +(w-s)*B*W*moment(q,Q.constant(1)),s*(s-1)*w*(w-1)*(w-s))
U=primitive(at(proper_remaining(a*s),a*w))
F0,F1=primitive(at(F,a)),primitive(at(F,a*s))
E2=exact_div(primitive(D2).resultant(U,"w"),aa**6*F0**6)
E3=exact_div(primitive(D3).resultant(U,"w"),aa**12*F0**6*F1**6)
H=primitive(D1)
O2=univariate(H.resultant(E2,"s"),fmpz_poly)
O3=univariate(H.resultant(E3,"s"),fmpz_poly)
assert (O2.degree(),O3.degree())==(1002,1050)
G=O2.gcd(O3)
scale=univariate(aa**96*F0**30,fmpz_poly)
quot,rem=divmod(G,scale)
assert not rem and quot.degree()==0 and G.degree()==306
print("Cubic model: exact outer degrees 1002 and 1050; gcd is the degree-306 nuisance factor.",flush=True)
