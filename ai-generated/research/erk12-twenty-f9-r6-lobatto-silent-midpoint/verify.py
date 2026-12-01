"""Actual nine-row source span and exact Lobatto moment identities."""
from pathlib import Path
import sys
import sympy as S
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"erk12-twenty-one-stage-mixing"))
from head import X, old_head, decoder, evaluation, level, fact, size
Q=S.Rational
def cancel(x):
    assert S.cancel(x)==0
def I(p,x):
    t=S.symbols("t")
    return S.integrate(p.subs(X,t),(t,0,x))
def source_check():
    A,b=old_head()
    F,D=decoder(A,b)
    P,_=evaluation(F)
    def rho(t):
        n=size(t)
        return S.Poly(Q(n,fact(t))*X**(n-1)-sum(x*X**i for i,x in enumerate(D*S.Matrix(P(t)))),X)
    for ts in level[1:6]:
        for t in ts:
            assert not rho(t)
    a=[rho(t)for t in level[6]]
    b=[rho(t)for t in level[7] if all(size(u)<=5 for u in t)]
    H=X*(X-1)*(2*X-1)
    U=[S.Poly(H*X**j,X) for j in range(4)]
    Z=[S.Poly(H,X),S.Poly(H*(2*X-1)**2,X)]
    def rank(p):
        return S.Matrix([[x.nth(j)for j in range(7)]for x in p]).rank()
    assert rank(a)==rank(a+Z)==2
    assert rank(a+b)==rank(a+b+U)==4
    for t in level[6]:
        f=rho(t);g=rho((t,))
        assert g.eval(0)==g.eval(1)==0
        cancel(g.eval(Q(1,2))-I(f.as_expr(),Q(1,2)))
    print("True F9 sources: 20 size-six, 28 prime size-seven, ranks 2 and 4, and all 20 actual unary parents.")
def quad():
    m=Q(1,2); w=X*(1-X)
    g4=S.Poly(S.jacobi(4,1,1,2*X-1),X).monic()
    g5=S.Poly(S.jacobi(5,1,1,2*X-1),X).monic()
    for j,p in [(4,g4),(5,g5)]:
        for k in range(j):cancel(I(w*p.as_expr()*X**k,1))
    assert g5.count_roots(0,1)==5 and g5.gcd(g5.diff()).degree()==0
    assert g4.gcd(g5).degree()==0 and g5.eval(m)==0
    nod=X*(X-1)*g5.as_expr()
    L=lambda q:I(S.cancel(nod/(X-q)),1)/S.diff(nod,X).subs(X,q)
    assert L(0)==L(1)==Q(1,42) and L(m)==Q(128,525)
    assert g4.eval(m)==Q(1,336)
    cancel(I((1-X)*g4.as_expr(),1)-L(0)*g4.eval(0)-Q(1,4410))
    h0=X*(X-1)*(2*X-1);h1=h0*(2*X-1)**2
    S0=X**2*(X-1)**2
    cancel(I(h0,X)-S0/2)
    cancel(I(h1,X)-(2*(2*X-1)**2+1)*I(h0,X)/3)
    assert I(h1,m)==I(h0,m)/3
    cancel(I(h1-h0/3,X)-S0*(2*X-1)**2/3)
    cancel(S.diff(S0,X).subs(X,m))
    cancel(I(S.diff(S0,X),X)-S0)
    print("Seven-node Lobatto constants, strict live midpoint/off-mid ratios, and u0=1/4410 verified exactly.")
if __name__=="__main__":
    source_check()
    quad()
