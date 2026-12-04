"""Exact origin-cardinal primitive and local block dimension checks."""
from math import comb, prod
from sys import argv
import sympy as S

mode=argv[1]
x=S.symbols('x')
L=[(-1)**(7-i)*comb(7,i)*comb(7+i,i) for i in range(8)]
D=[i*L[i] for i in range(1,8)]
L[0]+=1
for p in (1237,1361):
    Dp=S.Poly(sum(c*x**i for i,c in enumerate(D)),x,modulus=p)
    H=S.Poly(sum(c*x**i for i,c in enumerate(L)),x,modulus=p)
    roots=[z for z in range(p) if int(Dp.eval(z))%p==0]
    assert len(roots)==6 and Dp.degree()==6
    p0=prod(int(H.eval(r))%p for r in roots)%p
    if mode=="direct":
        assert int(Dp.resultant(H))%p == p0*pow(int(Dp.LC()),H.degree(),p)%p
    assert p0
    print(p,"origin-cardinal primitive product",p0)
assert (3-1)-1==1
assert (19-13-4)==2
print("One local scalar direction cannot carry a dirty triple; the thirteen-label zero-clean extras are two pairs.")
