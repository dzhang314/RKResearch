"""Exact resultant for four noncentral truthful Jacobi horizons."""
from sympy import symbols, Poly, Rational as Q, resultant, expand, rem, subresultants
from math import isqrt
from hashlib import sha256
from flint import fmpz_mod_poly_ctx
T,A,B,h=symbols("T A B h")
J=T**5-Q(5,2)*T**4+Q(25,11)*T**3-Q(10,11)*T**2+Q(5,33)*T-Q(1,132)
H=66*h**4-132*h**3+84*h*h-18*h+1
q=Poly(Poly(J,T).div(Poly(T-h,T))[0].as_expr(),T)
assert rem(q.as_expr()*(T-h)-J,H,h)==0
C=[q.nth(0)]
for i in range(1,4):C.append(expand(q.nth(i)*A**i-(B+5*(1-B)/(i+1))*C[-1]))
F=expand(C[3]-A**4)
G=expand(sum(h**i*C[i]*A**(2-i)/(i+2)for i in range(3))+h**3*A**3/5)
F,G=(rem(v,H,h)for v in (F,G))
# Form a small matrix over QQ[h], reduce only after the exact determinant.
res=rem(expand(resultant(F,G,B)),H,h)
fA=Poly(res,A)
assert fA.degree()==9 and min(i for (i,),c in fA.terms())==3
P=expand(res/A**3)
assert Poly(P,A).degree()==6
hpoly=Poly(H,h)
assert hpoly.is_irreducible and hpoly.count_roots(0,1)==4
norm=resultant(H,P,h)
den,nn=Poly(norm,A).clear_denoms()
n=nn.primitive()[1]
assert n.degree()==24 and max(abs(int(v)).bit_length() for v in n.all_coeffs())==109
assert n.count_roots()==8
k=97
assert all(k%d for d in range(2,isqrt(k)+1))
ff=fmpz_mod_poly_ctx(k);z=ff.gen()
qq=ff([int(c) for c in n.all_coeffs()[::-1]]).monic()
assert [int(v) for v in qq.coeffs()]==[48,5,68,23,48,66,4,89,9,63,48,31,13,83,15,8,39,84,62,9,73,68,51,84,1]
def frob(n):
    u=z; m=k**n; ans=ff.one()
    while m:
        if m%2:ans=ans*u%qq
        u=u*u%qq;m//=2
    return ans
assert frob(24)==z and all((frob(d)-z).gcd(qq)==ff.one() for d in (8,12))

rr=subresultants(F,G,B)
assert Poly(rr[-2],B).degree()==1
S1=Poly(rem(expand(rr[-2]),H,h),B)
s0=S1.nth(0);s1=S1.nth(1)
assert (Poly(s1,A).degree(),Poly(s1,h).degree(),Poly(s0,A).degree())==(3,3,4)
print("exact Res_B valuation 3 at A=0, remaining degree 6 over H4; primitive norm degree 24, irreducible Frobenius at 97")
print("8 real norm candidates; original linear subresultant generated with coefficient degrees 3,4 in A")
