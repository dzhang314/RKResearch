"""Fixed algebra for the normalized sigma-zero, nonzero-h pole veto."""
from itertools import combinations
from math import prod
import sympy as s

Y=s.Symbol("Y")
D5=132*Y**5-330*Y**4+300*Y**3-120*Y**2+20*Y-1
R=99*Y**4-231*Y**3+189*Y**2-63*Y+7
assert all(s.integrate(Y**(3+j)*(1-Y)*R,(Y,0,1))==0 for j in range(4))
p=113
assert s.isprime(p)
P=lambda f:s.Poly(f,Y,modulus=p)
D=P(D5)
roots=[j for j in range(p) if D.eval(j)%p==0]
assert roots==[7,21,57,93,107] and D.eval(0)%p and D.eval(1)%p
assert all(D.diff().eval(j)%p for j in roots)
out=[[],[],[],[]]
for a in roots:
    others=[j for j in roots if j!=a]
    pi=P(prod(Y-j for j in others))
    F=P(R*pi.eval(a)-R.subs(Y,a)*pi.as_expr()).exquo(P(Y-a))
    assert F.degree()==3
    by=F.compose(P(2*Y-1))
    out[0].append(F.eval(-1)%p)
    out[1].append(F.eval(2*a-1)%p)
    out[2].append(int(F.resultant(by))%p)
    for u,t in combinations(others,2):
        N=a*u*t%p
        H=((a-u)*(a-t)+u*t)%p
        z=(2*N-H)%p
        out[3].append(sum(int(F.nth(j))*z**j*H**(3-j) for j in range(4))%p)
assert all(x for row in out for x in row)
result=[(len(row),prod(row)%p) for row in out]
assert result==[(5,7),(5,29),(5,1),(30,11)]
print(p,result)
