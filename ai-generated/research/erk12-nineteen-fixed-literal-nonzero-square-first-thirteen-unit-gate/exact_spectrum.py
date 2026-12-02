"""Exact first-thirteen model norm, Gram cut, and surviving derivative line."""
from itertools import permutations
from math import prod
from sympy import QQ,CRootOf,Poly,symbols
from sympy.polys.rings import ring
from functools import reduce

perm = {n:[(p,(-1)**sum(p[i]>p[j] for i in range(n) for j in range(i+1,n)))
           for p in permutations(range(n))] for n in (4,5)}

def det(A):
    return sum(sign*prod(A[i][j] for i,j in enumerate(p)) for p,sign in perm[len(A)])

def check(K,x):
    R,X,a=ring('X,a',K);S,b=ring('a',K)
    D=132*X**5-330*X**4+300*X**3-120*X**2+20*X-1; F=X*D
    G,r=divmod(D,132*(X-x));assert not r
    dp=D/132
    J=lambda p:R.from_dict({(i+1,j):v/K.convert(i+1) for (i,j),v in p.items()})
    f=J(F);fx=f.evaluate(0,x)[(0,)]
    ext=lambda u:R.from_dict({(0,j):v for (j,),v in u.items()})
    re=lambda u,i:S.from_dict({(j,):v for (k,j),v in u.items() if i==k})
    def Hmap(H):
        return (J(H)-f*ext(J(H).evaluate(0,x)/fx)-a*(X-x)*H)%G
    cols=[Hmap(X**i) for i in range(2,7)]
    T=[[re(c,i) for c in cols] for i in range(4)]
    h=[(-1)**i*det([[r[j] for j in range(5) if j!=i] for r in T]) for i in range(5)]
    gg=reduce(lambda a,b:a.gcd(b),h)
    assert all(a.degree()==4 for a in h) and gg.degree()==0
    H=sum(ext(u)*X**(i+2) for i,u in enumerate(h))
    CC=[(H*X**i)%dp for i in range(5)]
    M=[[re(c,i) for c in CC] for i in range(5)]
    Fh=det(M)
    U=[(-1)**i*det([[r[j] for j in range(5) if j!=i] for r in M[1:]]) for i in range(5)]
    Ui=sum(ext(u)*X**i for i,u in enumerate(U))
    assert (H*Ui)%dp==ext(Fh)
    mm=[re((Ui*f*X**i)%dp,4) for i in range(3)]
    Gr=mm[0]*mm[2]-mm[1]**2
    assert Fh.degree()==16 and Gr.degree()==26
    while (g:=Gr.gcd(Fh)).degree()>0:
        Gr=Gr//g
    guess=b**6*(b+1)*(b+K.convert(1)/K.convert(4))*(b+K.convert(1)/K.convert(5))**2
    assert Gr.monic()==guess,Gr.monic()
    T,z=ring('X',K)
    ev=lambda b,p:T.from_dict({(i,):a for (i,),a in b.evaluate(1,K.convert(p)).items()})
    DD=ev(D,0);FF=ev(F,0);GG=ev(G,0)
    vl=z*FF.diff(0)
    inv,_,gg=vl.gcdex(DD/132);assert gg==T.one
    HH=ev(H,-K.one/K.convert(5))
    kk=(HH*inv)%(DD/132)
    kk1=(HH.diff(0)*inv)%(DD/132)
    ub=kk1%GG
    assert kk.degree()==1 and kk.evaluate(0,K.one)==K.zero
    assert ub.degree()==0 and kk1==ub
    print("exact model norm 16, Gram 26 -> 10; surviving unit and derivative identities")
    return H

q=symbols('q');m=66*q**4-132*q**3+84*q**2-18*q+1
assert Poly(m,q,domain=QQ).is_irreducible
L=QQ.algebraic_field(CRootOf(m,0))
for K,x in ((QQ,QQ(1,2)),(L,L.unit)):check(K,x)
