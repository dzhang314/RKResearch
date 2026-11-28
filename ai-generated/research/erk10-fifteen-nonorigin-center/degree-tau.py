#!/usr/bin/env python3
"""Exact degree, discriminants and valuation signatures of the center's field."""
import sys,json,sympy as S
from pathlib import Path
from fractions import Fraction as F
from math import isqrt,lcm
Y=S.symbols("X")
def P(x):return S.Poly(sum(F(v)*Y**j for j,v in enumerate(x)),Y,domain=S.QQ)
def unit(p,q):return F(q).denominator%p and F(q).numerator%p
def mod(x,p):
    x=F(x);return x.numerator*pow(x.denominator,-1,p)%p
def nonresid(x,p):return unit(p,x) and pow(mod(x,p),(p-1)//2,p)==p-1
def fm(poly,p):
    den=lcm(*(F(v).denominator for v in poly.all_coeffs()))
    assert den%p
    return S.Poly((den*poly).as_expr(),Y,modulus=p)
def square(q):
    a=F(q)
    return a>=0 and isqrt(a.numerator)**2==a.numerator and isqrt(a.denominator)**2==a.denominator
def val(q,p):
    if not q:return 999
    q=F(q); a,b=q.numerator,q.denominator;n=0
    while a%p==0:a//=p;n+=1
    while b%p==0:b//=p;n-=1
    return n
def ff(z):
    u=F(z)
    return [S.factorint(s,limit=100000)for s in (u.numerator,u.denominator)]
d=json.loads(Path(sys.argv[1]).read_text())
r=d["relations"]; C=P(r["R"])
assert C.degree()==3 and C.LC()==1 and all(fm(C,13).eval(i)%13 for i in range(13))
U0,U1,U2=map(P,r["g"])
Z0,Z1,Z2=[[P(q)for q in a] for a in r["a"]]
assert U2.is_one and all(not col[1] for col in (Z0,Z1,Z2)) and Z2[0].is_one
A=(U1*U1-4*U0)%C
B=(Z1[0]**2-4*Z0[0])%C
D=C.discriminant()
N1,N2=[C.resultant(x)for x in (A,B)]
print("cubic irreducible mod13; disc nonsquare",not square(D),flush=True)
assert all(not square(q)for q in (D,N1,N2,N1*N2))
for q in (D,N1,N2,N1*N2):
    p=next(p for p in S.primerange(3,300)if nonresid(q,p))
    print("rational nonsquare witness prime",p,"value",mod(q,p),flush=True)
print("two independent squareclasses over cubic; literal field degree 12",flush=True)
for name,z in (("disc",D),("inner",N1),("head",N2)):
   print(name,"factor numerator denominator",ff(z),flush=True)
   n=abs(F(z).numerator)
   for p,e in ff(z)[0].items():
      if p<3 or not S.isprime(p) or not e%2:continue
      try:goodC=fm(C,p); a=fm(A,p); b=fm(B,p)
      except AssertionError:continue
      print(" p",p,"disc val",val(D,p),"norm vals",val(N1,p),val(N2,p),
            "gcds",S.gcd(goodC,a).degree(),S.gcd(goodC,b).degree(),flush=True)

assert d['clocks'][8]==[[['1/2','-7/4','0'],['1','0','0']],[['0','0','0'],['0','0','0']]]
assert d['clocks'][9]==[[['1','0','0'],['-1','0','0']],[['0','0','0'],['0','0','0']]]
assert d['clocks'][13]==[[['1','0','0'],['0','0','0']],[['-1','0','0'],['0','0','0']]]
print("physical clocks 9,10,14 equal 1−e,1−d,1−a; tau=d*e is recovered",flush=True)
