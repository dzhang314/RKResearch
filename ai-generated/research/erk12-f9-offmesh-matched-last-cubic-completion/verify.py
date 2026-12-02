"""Exact specialized cubic, old contact and original frozen-mesh separation."""
from fractions import Fraction as F
from pathlib import Path
import os
import sympy as S
T=S.symbols('T')
a,r,k,b=map(S.Rational,('1/2','1/2','3/4','53/100'))
J=T**5-S.Rational(5,2)*T**4+S.Rational(25,11)*T**3-S.Rational(10,11)*T**2+S.Rational(5,33)*T-S.Rational(1,132)
P=(1-T)*(a-T)*(2*(k-T))
J0=(1-T)**2*(T-a)**2/2
U0=J0-J0.subs(T,k)*(1-T)*J/((1-k)*J.subs(T,k))
Q0=(264*T**3-330*T**2+85*T-3)/14
assert S.expand(U0-P*Q0)==0
chi=4*(b-k)**2/r**2-S.Rational(1,3)
assert chi==S.Rational(827,1875) and J.subs(T,a)==0 and J.subs(T,b)!=0
C=288328*T**3-430410*T**2+184045*T-28731
assert S.expand(P/(3*r*r)-chi*Q0+C/26250)==0
lo,hi=S.Rational(913,1000),S.Rational(914,1000)
assert S.discriminant(C,T)<0 and C.subs(T,lo)<0<C.subs(T,hi)
print('Exact genuine penultimate cubic, one real root in (913/1000,914/1000); matched old clock is not Jacobi')
P=Path(os.getenv('RK_RESEARCH_DIR',Path(__file__).resolve().parent.parent))
P=P/'erk12-f9-offmesh-active-origin-matched-last-eleven'/'centres.txt'
if not P.exists():P=Path(__file__).resolve().parent.parent/P.parent.name/'centres.txt'
roots=list(map(F,P.read_text().split()))
labels=roots+[F(x)for x in ('0','61/100','83/100','4/25','53/100','3/4','1')]
lo,hi=F(913,1000),F(914,1000)
assert len(labels)==11 and all(t+F(1,10**91)<lo or t-F(1,10**91)>hi for t in labels)
print('None of the eleven original frozen scalar label enclosures can supply the actual penultimate read')
