"""Exact moment and affine probe for a distinct raw physical12."""

from functools import reduce

import sympy as sp


X, p, a = sp.symbols("X p a")
Y = 1 - X
F0 = X*(-1 + 20*X - 120*X**2 + 300*X**3 - 330*X**4 + 132*X**5)
W = Y**2*(Y-p)**2/4
B = Y**3*(6*Y**2-15*p*Y+10*p**2)/120
C = Y**4*(2*Y**2-6*p*Y+5*p**2)/240


def J(q):
    return sp.Poly(q,X).integrate().as_expr()


def P(q):
    return sp.Poly(q,p,a,domain=sp.QQ)


def strip(q):
    q=P(q)
    assert not q.is_zero
    i,j=(min(m[i] for m,c in q.terms()) for i in range(2))
    return q.exquo(P(p**i*a**j))


rows=[]
for w in ((X-a)*W-B, (X-a)*Y*W-Y*B+C, (X-a)*B-C, C):
    vals=[J(w*X**(i+2)).subs(X,1) for i in range(4)]
    scale=sp.ilcm(*(P(k).clear_denoms()[0] for k in vals))
    rows.append([sp.expand(k*scale) for k in vals])
rows.append([a**i for i in range(4)])
M=sp.Matrix(rows)

m0,m1=(strip(M[list(i),:].det(method="domain-ge"))
       for i in ((0,1,2,3),(1,2,3,4)))
assert (m0.degree_list(),m1.degree_list())==((5,3),(4,5))

c=[(-1)**i*M[:3,[j for j in range(4) if j!=i]].det(method="domain-ge") for i in range(4)]
g=reduce(sp.gcd,c)
assert g==440*p**2
c=[sp.cancel(k/g) for k in c]
F=sum(k*X**i for i,k in enumerate(c))
f=X**2*F
df=sp.diff(f,X)
cols=[sp.Poly(sp.cancel(k),X) for k in (
    (X-a)*F, ((X-a)*df-2*a*c[0]*F0)/X**2, (X-a)*df/X, J(f)/X**2
)]
C4=sp.Matrix([[col.nth(i) for col in cols] for i in range(4)])
m2=strip(C4.det(method="domain-ge"))
assert m2.degree_list()==(12,15)

raw=[sp.Poly(sp.resultant(m0.as_expr(),q.as_expr(),a),p,domain=sp.QQ)
     for q in (m1,m2)]
assert tuple(q.degree() for q in raw)==(33,109)
guard=sp.Poly(p**6,p,domain=sp.QQ)
proj=[q.exquo(guard) for q in raw]
assert tuple(q.degree() for q in proj)==(27,103)
assert sp.gcd(*proj).degree()==0
good=[sp.Poly(q.clear_denoms()[1].primitive()[1].as_expr(),p,modulus=13)
      for q in proj]
assert tuple(q.degree() for q in good)==(27,103)
assert sp.gcd(*good).degree()==0
print(13,(27,103),0)
