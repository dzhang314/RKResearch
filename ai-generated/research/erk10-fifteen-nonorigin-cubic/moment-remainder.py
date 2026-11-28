#!/usr/bin/env python3
"""Exact generic terminal moments/remainder and 37-adic cubic certificate."""
from fractions import Fraction as F
import sys,sympy as S
from compact import compact,eq_poly
from spectrum import L4,val,mul,moment,nodes
c,R,s,p,t,y=S.symbols("c R s p tau Y")
D=210*c**4-336*c**3+168*c**2-28*c+1
o=S.div(D-1,c,c)[0]
V=(75*c**3-108*c**2+45*c-5)-3*(175*c**3-244*c**2+97*c-10)*y+3*(350*c**3-476*c**2+183*c-18)*y**2-15*(42*c**3-56*c**2+21*c-2)*y**3
B=y*(y-1)*(y-c)
I=lambda pol:S.expand(sum(a/(k+1)for (k,),a in S.Poly(pol,y).terms()))
e=[I(B*V*y**k)for k in range(7)]
assert [S.expand(840*x) for x in e[:4]]==[S.expand(D+1),c,c*c,c*c*c]
Q=S.Poly((y*y-s*y+p)*(y*y-c*y+t*(1+o*y)),y)
def nu(F):
    v=[I(B*F*y**k)for k in range(4)]
    return sum(Q.nth(j)*sum(y**k*v[j-k-1]for k in range(j))for j in range(1,5))
h=[I(B*V*Q.as_expr()*y**j)for j in range(2)]
L=y*(y-c)
assert S.expand(nu(L*V)-h[0]*y-(h[1]-c*h[0])
           -(c*t*D*(p-(c-s+2*p/c)*y)/840)).cancel()==0
print("terminal moments E0=(D+1)/840, E1=c/840, E2=c²/840, E3=c³/840")
print("generic remainder rem_Q[Y(Y−c) nu_V]=(c τ D/840)N0 verified")
for choice,prime in ((("1/2","2/3","1/4"),13),(("1/3","2/5","3/5"),37)):
    cc,g,rr=map(F,choice)
    dd,Delta,Ns,Np,C,_=compact(cc,g,rr,verify=True)
    cpoly=eq_poly(C).clear_denoms()[1].primitive()[1]
    if cpoly.LC()<0:cpoly=-cpoly
    assert cpoly.degree()==3 and cpoly.LC()%prime and all(cpoly.eval(k)%prime for k in range(prime))
    print("outer inputs",choice,"h,f",dd["h"],dd["f"],"ascending cubic",list(reversed(cpoly.all_coeffs())),
          "no projective root modulo",prime)
    if prime==37:
        h0,f0=dd["h"],dd["f"];pt=val([F(0)]+L4(),cc)
        D1=moment(mul(mul([F(1),F(-1)],nodes([g,rr])),dd["JM"]))
        D2=moment(mul(mul([F(1),F(-1)],nodes([g,h0,rr])),dd["M"]))
        gs=[cc,f0,f0-cc,D1,D2,pt,val(dd["JM"],cc)/pt/cc,dd["T"][0],dd["k"]+dd["ell"]]
        r=lambda x:F(x).numerator*pow(F(x).denominator,-1,prime)%prime
        assert list(map(r,gs))==[25,33,8,34,3,21,16,34,32]
        cs=list(map(r,reversed(eq_poly(C).all_coeffs())))
        assert cs==[22,18,27,19]
        print("37-adic reconstruction/scale guards",list(map(r,gs)),
              "unscaled cubic modulo 37",cs,"covers c,g,R=(25,30,8) mod37")
