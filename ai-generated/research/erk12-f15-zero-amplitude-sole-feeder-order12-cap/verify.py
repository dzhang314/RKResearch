"""Signed interpolation remainders and exact Jacobi kernel dimension."""
import sympy as S

X=S.symbols("X")
a=S.symbols("a:9");c=S.symbols("c:9")
K=X**9+sum(v*X**i for i,v in enumerate(a))
L=sum(v*X**i for i,v in enumerate(c))
for j in (1,2):
    q,r=S.div(X**j*L.subs({c[k]:0 for k in range(9-j,9)}),K,X)
    assert q==0 and S.degree(r,X)<=8
    top=X**j*L.subs({c[k]:0 for k in range(10-j,9)})
    q,r=S.div(top,K,X)
    assert q==c[9-j] and S.degree(r,X)<=8
    assert S.expand(r-top+c[9-j]*K)==0
u=((),)*5
def size(t):return 1+sum(size(v)for v in t)
assert [size((u,)+ ((),)*j)for j in (1,2)]==[8,9]
M=S.Matrix([[S.Rational(1,(j+k+2)*(j+k+3))for k in range(6)]for j in range(5)])
assert M[:,:5].det()>0 and M.rank()==5
J=S.Poly(S.jacobi(5,1,1,2*X-1),X).monic()
assert M*S.Matrix([J.nth(i)for i in range(6)])==S.zeros(5,1)
print("true marked parent grades 8 and 9; exact old-K9 remainders")
print("reflected degree ceiling 11; exact Jacobi J5 kernel dimension one")
