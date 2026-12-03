"""Integer cardinal expansion versus finite-field barycentric-nullspace test, including collisions."""
from itertools import combinations,product
from math import prod
from random import Random
N=Random(72569311)
tot=zeros=repeats=masszero=nontriv=0
for p in (5,7,101):
    for rep in range(400):
        c=[N.randrange(p) for _ in range(5)]
        if p==101 and rep%3==0:c[1]=c[0]
        if rep%11==0:c=[c[0]]*5
        r=[N.choice([1,-1,2,-2])%p for _ in c]
        v=[0]*5
        for ids in combinations(range(5),4):
            mult=N.randrange(p)
            for k,i in enumerate(ids):
                ids3=[j for j in ids if j!=i]
                vd=prod(c[j]-c[l] for l,j in combinations(ids3,2))
                v[i]=(v[i]+(-1)**k*mult*vd)%p
        assert all(sum(a*z**k for a,z in zip(v,c))%p==0 for k in range(3))
        for j in range(5):
            if v[j]==0 and N.randrange(2)==0:r[j]=0
        d=[(v[i]*pow(r[i],-1,p))%p if r[i] else N.randrange(p) for i in range(5)]
        M=[sum(v*z**k for v,z in zip(r,c))%p for k in range(5)];V=[];E=[]
        for i,z in enumerate(c):
            roots=[w for j,w in enumerate(c) if i!=j]
            co=[(-1)**k*sum(prod(a) for a in combinations(roots,k)) for k in range(5)]
            V.append(sum(a*b for a,b in zip(reversed(co),M))%p);E.append(prod(z-w for w in roots)%p)
            assert V[i]==r[i]*E[i]%p
        affine=lambda z:sum(vj*wj**4 for vj,wj in zip(v,c))-(sum(c)-z)*sum(vj*wj**3 for vj,wj in zip(v,c))
        I=[((c[1]-z)*V[0]*d[0]+(z-c[0])*V[1]*d[1])%p for z in c]
        assert all((V[i]*d[i]-affine(z))%p==0 and (I[i]-(c[1]-c[0])*V[i]*d[i])%p==0 for i,z in enumerate(c))
        W=[a*b%p for a,b in zip(V,E)]
        T=sum(y*y*prod(w for j,w in enumerate(W) if i!=j) for i,y in enumerate(I))%p
        sq=sum(w*y*y for w,y in zip(r,d))%p
        assert T==(c[1]-c[0])**2*prod(W)*sq%p
        tot+=1;zeros+=sq==0;repeats+=len(set(c))!=5;masszero+=0 in r;nontriv+=T!=0
assert min(zeros,repeats,masszero,nontriv)>0
print('five-site controls',tot,'genuine square-zero',zeros,'repeated clocks',repeats,'zero individual masses',masszero,'nonzero raw controls',nontriv)
print('finite arithmetic tests the universal identity only; no modular-to-characteristic-zero inference')
