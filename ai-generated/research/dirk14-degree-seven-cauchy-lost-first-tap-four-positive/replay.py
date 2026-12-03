from fractions import Fraction
import sympy as S
q=S.sqrt(6)
K=S.QQ.algebraic_field(q)
zero,one=K.zero,K.one
cast=lambda n: K.from_sympy(S.Rational(n))
power=lambda X,j:[x**j for x in X]
dot=lambda a,b:sum((x*y for x,y in zip(a,b,strict=True)),start=zero)
def solve(M,B):
    A=[r[:]+[v]for r,v in zip(M,B,strict=True)]
    n=len(B)
    for j in range(n):
        i=next(i for i in range(j,n)if A[i][j]!=zero)
        A[i],A[j]=A[j],A[i]
        f=A[j][j]
        A[j]=[a/f for a in A[j]]
        for i in range(n):
            if i!=j:
                v=A[i][j]
                A[i]=[a-v*b for a,b in zip(A[i],A[j],strict=True)]
    return [L[-1]for L in A]
def primitive_rule(X,R):
    return solve([power(X,j)for j in range(len(X))],R)
def replay(s):
    a,b=cast(Fraction(1,12)),cast(Fraction(1,3))
    c=b*K.from_sympy((7+s*2*q)/5)
    x=b*K.from_sympy((6+s*q)/3)
    assert x==5*(b+c)/6
    assert 5*c*c-14*b*c+5*b*b==zero
    # The written rational bounds show all clocks are interior in both real embeddings.
    X=[zero,a,b,c,x]
    assert len(set(X))==5
    coef=a*(b-a)*(b-2*a)/2
    assert b-2*c!=zero and a-b!=zero
    gc=c**3*(2*b-c)/(6*a*(a-b)*(b-2*c))
    A=[[zero],
       [a/2,a/2],
       primitive_rule(X[:3],[b**(j+1)/(j+1)for j in range(3)]),
       primitive_rule(X[:4],[c**(j+1)/(j+1)for j in range(3)]+[c**4/4+coef*gc]),
       primitive_rule(X,[x**(j+1)/(j+1)for j in range(5)])]
    assert all(len(L)==i+1 for i,L in enumerate(A))
    assert A[3][1]==gc
    assert A[4][1]==zero and A[4][2]!=zero and A[4][3]!=zero
    act=lambda v:[dot(L,v[:i+1])for i,L in enumerate(A)]
    D=lambda j:[u-z**(j+1)/(j+1)for u,z in zip(act(power(X,j)),X,strict=True)]
    h=D(2)
    assert h==[zero,a**3/6,zero,zero,zero]
    g=[z/h[1] for z in act(h)]
    assert g[2]==b**3/(6*a*(b-a))!=zero and g[3]==gc!=zero
    assert g[0]==g[4]==zero
    assert D(0)==D(1)==[zero]*5
    assert all(z[4]==zero for z in [D(j)for j in range(5)])
    d3=D(3)
    k=(d3[1]-coef*g[1])/h[1]
    assert d3==[k*hi+coef*gi for hi,gi in zip(h,g,strict=True)]
    Xg=[z*gi for z,gi in zip(X,g,strict=True)]
    W=[h,g,Xg]
    det=h[1]*g[2]*g[3]*(c-b)
    assert det!=zero
    for v in [D(4),act(g)]:
        cf=solve([[z[i]for z in W]for i in (1,2,3)],v[1:4])
        assert [dot(list(L),cf)for L in zip(*W,strict=True)]==v
    assert act([z*hi for z,hi in zip(X,h,strict=True)])==[a*h[1]*gi for gi in g]
    print(f"Embedding {s:+d}: five literal causal rows including origin; zero first tap, two live later taps, all scalar and both raw marked actions.")
for s in (-1,1):replay(s)
