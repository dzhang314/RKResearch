"""Exact fixed external-origin ERK12 residue: split gates and last-bank debits."""
from math import prod
import sympy as s
X,r,d=s.symbols("X r d")
L=s.Poly(s.legendre(6,2*X-1),X)
J=s.Poly(s.jacobi(5,0,1,2*X-1),X)
Splits=[
 (L,383,[53,121,136,248,263,331],60),
 (J,2267,[412,790,1234,1300,1419],1583),
]
for H,p,roots,receipt in Splits:
    assert H.degree()==len(set(roots)) and H.LC()%p
    assert all(x not in (0,1) and H.eval(x)%p==0 for x in roots)
    vals=[]
    for x in roots:
        for eta in roots:
            if x==eta: continue
            G=s.Poly(s.prod(X-z for z in roots if z not in (x,eta)),X)
            vals.append(sum(int(c)*(1-pow(x,i+1,p))*pow(i+1,-1,p)
                            for (i,),c in G.terms())%p)
    assert len(vals)==len(roots)*(len(roots)-1)
    assert prod(vals)%p==receipt
    print(f"fixed upper {H.degree()}: {len(vals)} pairs, product {receipt} mod {p}")
D=12*r*r*(30*r**3-50*r**2+35*r-9)
N=50*r**3-78*r*r+33*r-3
Delta=10*r*r-8*r+1
K=300*r**5-1060*r**4+1260*r**3-660*r*r+147*r-9
U=-2*r*(2*r-1)*(5*r-3)*(10*r*r-3)
C=[d*r**n+s.Rational(1,(n+1)*(n+2)) for n in range(4)]
T=s.Matrix([[C[n+1],-C[n],C[n+1]/(n+1)] for n in range(3)])
assert s.expand(T.det()+d*(D*d-N)/4320)==0
M=T[:2,:2].subs(d,N/D)
R=T[:2,2].subs(d,N/D)
assert s.cancel(M.det()-(2*r-1)**2*(3*r-1)*Delta/(48*r*r*(30*r**3-50*r*r+35*r-9)))==0
kw=M.inv()*R
assert s.cancel(kw[1]/kw[0]-U/K)==0
assert s.cancel(kw[0]-K/(3*Delta*(30*r**3-50*r*r+35*r-9)))==0
assert s.expand((r/3-r/4)-r/12)==0
guard=[D,N,(2*r-1)*(3*r-1)*Delta,K,U,U-K,U-r*K]
for H,p,roots,receipt in [
 (L,193,[37,47,51,143,147,157],[7,31,168,72,2,37,101]),
 (J,1489,[196,419,1015,1163,1406],[146,803,402,372,1426,738,531]),
]:
    assert H.degree()==len(set(roots)) and H.LC()%p
    assert all(x not in (0,1) and H.eval(x)%p==0 for x in roots)
    vals=[[int(P.subs(r,(1-eta)*pow(1-x,-1,p)%p))%p for P in guard]
          for x in roots for eta in roots if x!=eta]
    assert [prod(v)%p for v in zip(*vals)]==receipt
    print(f"fixed ratio {H.degree()}: degree-preserving guard products {receipt} mod {p}")
