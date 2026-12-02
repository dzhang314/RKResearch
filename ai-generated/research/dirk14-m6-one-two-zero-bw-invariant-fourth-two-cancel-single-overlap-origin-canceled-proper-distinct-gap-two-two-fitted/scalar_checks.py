from fractions import Fraction as F
from itertools import combinations
from math import prod
from sys import argv
assert argv[1:] in ([],["direct"])
direct=argv[1:]==["direct"]

def hull(xs):
    n=len(xs)
    if direct:
        return [(-1)**(n-k)*sum(prod(q) for q in combinations(xs,n-k)) for k in range(n+1)]
    g=[F(1)]
    for s in xs:
        g=[-s*g[0]]+[g[k-1]-s*g[k] for k in range(1,len(g))]+[g[-1]]
    return g

def val(f,x):
    return sum(a*x**i for i,a in enumerate(f))

def integrate(f,x):
    if direct:
        p=[F(0)]+[a/F(i+1) for i,a in enumerate(f)]
        y=F(0)
        for a in p[::-1]: y=x*y+a
        return y
    return sum(F(a)*x**(i+1)/F(i+1) for i,a in enumerate(f))

def eliminate(n,aug):
    a=[list(map(F,row)) for row in aug]
    for i in range(n):
        piv=next(k for k in range(i,len(a)) if a[k][i])
        a[i],a[piv]=a[piv],a[i]
        a[i]=[x/a[i][i] for x in a[i]]
        for k in ((k for k in range(n) if i!=k) if direct else range(i+1,n)):
            q=a[k][i]
            a[k]=[x-q*y for x,y in zip(a[k],a[i])]
    return a

def cards(xs):
    if direct:
        n=len(xs)
        row=[[x**i for i in range(n)]+[int(k==j) for j in range(n)]
             for k,x in enumerate(xs)]
        a=eliminate(n,row)
        return {t:tuple(a[i][n+k] for i in range(n)) for k,t in enumerate(xs)}
    return {t:tuple(F(u,prod(t-s for s in xs if s!=t))
                    for u in hull([s for s in xs if s!=t])) for t in xs}

ct=0
for shift in (F(-2),F(-1),F(0),F(1),F(2)):
    S=tuple(F(k,11)+shift for k in (1,2,3,5,7,9))
    assert 0 not in S
    C=cards((F(0),)+S)
    G=hull(S)
    e={t:F(1,prod(t-s for s in S if s!=t)) for t in S}
    assert tuple(sum(e[t]*t**k for t in S) for k in range(6))==(0,0,0,0,0,1)
    M0=[[integrate(C[t],s) for t in S] for s in S]
    eliminate(6,M0)
    for a in S:
        R=[t for t in S if t!=a]
        f=hull(R); eta=a*val(f,a)
        assert tuple(t/eta for t in [F(0)]+f)==C[a]
        for r in (F(0),F(-3,17),F(1),F(5,3),F(17,13)):
            if r in S or r==0: continue
            for u in ((F(1),F(0)),(F(-1),F(4,7)),(F(3,5),F(-2))):
                q=[F(0)]+list(u)
                assert val(q,r)!=0
                if direct:
                    cr=cards(tuple(R))
                    read=sum(val(q,t)*val(cr[t],r) for t in R)
                    assert read==val(q,r)
                    z=read/val(f,r)
                else:
                    z=val(q,r)/val(f,r)
                w=sum(t*val(u,t)*F(1,(t-r)*prod(t-s for s in R if s!=t))
                      for t in R)
                assert w==-z and w!=0
                ct+=1
assert ct==360
print("5 exact cardinal systems; 360 guarded partial-fraction checks; anchored primitive invertibility sanity check")
