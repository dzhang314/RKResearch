
import sympy as S
from itertools import combinations,permutations
z,T,X,v=S.symbols("z T X v")
A=3*z-2;B=z*(4*z-3);a=A/B
Pj={j:T**j-S.Rational(6*j,(j+1)*(j+2))*T+S.Rational(2*j-2,(j+1)*(j+2)) for j in range(2,6)}
R={2:a**3/12,3:a**2*(2*a+1)/20,4:a*(3*a**2+2*a+1)/30,5:(4*a**3+3*a**2+2*a+1)/42}
L={2:(3*z-2)/12,3:(4*z**2+3*z-4)/20,4:(5*z**3+4*z**2+3*z-6)/30,5:(6*z**4+5*z**3+4*z**2+3*z-8)/42}
E={j:S.cancel(L[j]*R[2]-L[2]*R[j]) for j in (3,4,5)}
assert E[3]==0
assert S.cancel(E[4]+(z-1)**2*A**2/(360*z*(4*z-3)**3))==0
assert S.cancel(E[5]+(z-1)**2*A*(10*z**2-z-4)/(504*z*(4*z-3)**3))==0
u=-S.Rational(5,7)*(10*z**2-z-4)/A
assert S.cancel(E[5]+u*E[4])==0
w=S.cancel(-(R[5]+u*R[4]+v*R[3])/R[2])

P=S.Poly(Pj[5]+u*Pj[4]+v*Pj[3]+w*Pj[2],T)
F=S.Poly(S.expand(P.as_expr()*(T-1)*(T-z)),T)
coeff=[S.cancel(F.nth(k)*a**(7-k)) for k in range(8)]
lookup=[S.cancel(sum(coeff[k]/((i+k+2)*(i+k+3)) for k in range(8))) for i in range(7)]
D=S.lcm([S.Poly(x.as_numer_denom()[1],z,v,domain=S.QQ).as_expr() for x in lookup]); assert S.cancel(D/(z**5*(4*z-3)**6)).is_nonzero and S.cancel(D/(z**5*(4*z-3)**6)).is_Rational
lookup=[S.Poly(S.cancel(D*x),v) for x in lookup]
M=[[S.Poly(lookup[i+1].nth(0),z,domain=S.QQ),S.Poly(lookup[i+1].nth(1),z,domain=S.QQ),-S.Poly(lookup[i].nth(0),z,domain=S.QQ),-S.Poly(lookup[i].nth(1),z,domain=S.QQ)] for i in range(6)]
const0=S.Poly(0,z,domain=S.QQ);const1=S.Poly(1,z,domain=S.QQ)
def prod(l):
 p=const1
 for x in l:p*=x
 return p
G=const0
num=0
for I in combinations(range(6),4):
 P=sum(((-1)**sum(p[i]>p[j] for i in range(4) for j in range(i+1,4))*prod(M[I[i]][p[i]] for i in range(4)) for p in permutations(range(4))),const0)
 assert P.degree()==40
 G=S.gcd(G,P)
 num+=1
assert num==15 and G==S.Poly(z**4*A**4*(4*z-3)**2,z,domain=S.QQ).monic()
print("singular cleared minors",num,"degree",40,"gcd z^4*(3z-2)^4*(4z-3)^2 up to unit",flush=True)
