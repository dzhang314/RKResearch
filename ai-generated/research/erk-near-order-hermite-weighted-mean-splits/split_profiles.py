#!/usr/bin/env python3
"""All integer head/tail splits: exact principal histogram without large trees."""
from parametric import *
from functools import cache
from core import trees,fac,sym,size
from math import sqrt

def spec(p,q):
    s=p-q-1;assert q>=s>=0 and q>=1
    return s,Q(q+1,p+1),Q((-1)**(s+1),comb(p,s))

def residual(t,p,q,ec):
    factor=Q(1)
    while t:
        big=[c for c in t if size(c)>q]
        if not big:return Q(0)
        assert len(big)==1
        t=big[0];m=size(t)
        if m==q+1:return factor*ec
        factor*=-Q(m,p+1-m)
    return Q(0)

@cache
def log_multiset(l,n):
    # log(sum_i x^i/(i!)^l), independently evaluate F'/F.
    a=[Q(1,factorial(k)**l)for k in range(n+1)]
    v=inv(a,n+1)
    return (Q(0),)+tuple(sum((j*a[j]*v[k-j]for j in range(1,k+1)),Q(0))/k for k in range(1,n+1))

@cache
def forest(q,l,N):
    """Sum weight^l over forests, child grades <=q, with total grades 0..N."""
    L=[Q(0)]*(N+1)
    for k in range(1,min(q,N)+1):
        ell=log_multiset(l,N//k)
        for j in range(1,N//k+1):L[k*j]+=ell[j]*weight_sum(k,l*j)
    f=[Q(1)]
    for k in range(1,N+1):f.append(sum((j*L[j]*f[k-j]for j in range(1,k+1)),Q(0))/k)
    return tuple(f)

@cache
def weight_sum(k,l):
    if k==1:return Q(1)
    return forest(k-1,l,k-1)[-1]/k**l

def nonzero_sum(p,q,l,beta):
    """Aligned principal coefficient powers over the exact nonzero support."""
    s,a,ec=spec(p,q);n=p+1;F=forest(q,l,n-1);W=weight_sum(q+1,l)
    H=[Q(0)]*(n+1)
    for k in range(q+2,n+1):
        z=abs(ec)**beta*W*F[k-q-2]
        for m in range(q+2,k):
            z+=abs(Q(m,n-m))**beta * H[m]*F[k-m-1]
        H[k]=z/k**l
    return H[n]

def direct(p,q):
    s,a,ec=spec(p,q);M,b,ix=one_factory(p,q,a)
    def mult(v,w):return tuple(sum((v[o+j]*w[o+k-j]for j in range(k+1)),Q(0))for bi,o,k in ix)
    def av(v):return tuple(sum((x*y for x,y in zip(row,v)),Q(0))for row in M)
    def bv(v):return sum((x*y for x,y in zip(b,v)),Q(0))
    one=tuple(Q(not k)for bi,o,k in ix)
    @cache
    def ap(t):return av(phi(t))
    @cache
    def phi(t):
        x=one
        for c in t:x=mult(x,ap(c))
        return x
    for k in range(1,p+1):
        assert all(fac(t)*bv(phi(t))==1 for t in trees(k))
    R=[]
    for t in trees(p+1):
        z=fac(t)*bv(phi(t))-1;assert z==residual(t,p,q,ec)
        R.append((z,Q(1,fac(t)*sym(t))))
    for l,beta in ((0,0),(0,1),(0,2),(1,1),(2,2)):
        assert nonzero_sum(p,q,l,beta)==sum((abs(v)**beta*w**l for v,w in R if v),Q(0)),(p,q,l,beta)
    for l in (0,1,2):assert weight_sum(p+1,l)==sum((w**l for _,w in R),Q(0))

def summarize_split(p,q):
    s,a,ec=spec(p,q);n=p+1;A,b,ix=one_factory(p,q,a)
    # B(p+1)-moment, tower column terminal, and all simplifying pairings.
    one=tuple(Q(not k)for bi,o,k in ix)
    def mult(v,w):return tuple(sum((v[o+j]*w[o+k-j]for j in range(k+1)),Q(0))for bi,o,k in ix)
    def av(v):return tuple(sum((x*y for x,y in zip(row,v)),Q(0))for row in A)
    def bv(v):return sum((x*y for x,y in zip(b,v)),Q(0))
    c=av(one);cp=[one]
    for k in range(n):cp.append(mult(cp[-1],c))
    assert all(bv(cp[k])==Q(1,k+1)for k in range(p+1)) # B(p+1)
    for k in range(q):assert av(cp[k])==tuple(x/(k+1)for x in cp[k+1])
    for k in range(1,s+1):
        for j in range(p):
            e=tuple(Q(i==j)for i in range(p))
            assert bv(mult(cp[k-1],av(e)))==(bv(e)-bv(mult(cp[k],e)))/k
    assert n*(q+1)*bv(mult(cp[s],av(cp[q])))-1==ec
    N=weight_sum(n,0);nz=nonzero_sum(p,q,0,0)
    assert N.denominator==1 and nz.denominator==1
    M=max(Q(1),*(abs(x)for row in A for x in row),*map(abs,b))
    vals={}
    for label,l,beta in (('relativeL1',0,1),('relativeL2',0,2),('conventionalL1',1,1),('conventionalL2',2,2)):
        xx=nonzero_sum(p,q,l,beta)/weight_sum(n,l)
        vals[label]=dict(exactPower=str(xx),value=float(xx)if beta==1 else sqrt(float(xx)))
    assert Q(vals['conventionalL1']['exactPower'])==Q(1,comb(p,s+1))
    return dict(p=p,q=q,s=s,a=str(a),ec=str(ec),trees=int(N),zeros=int(N-nz),coefficientCap=str(M),
                coefficientCapFloat=float(M),blocks=3 if s else 2,nnzA=sum(bool(v)for row in A for v in row),nnzb=sum(bool(v)for v in b),norms=vals)

def main():
    ans=[]
    for p in range(2,21):
        for q in range(max(1,p//2),p):
            s,a,ec=spec(p,q);z=summarize_split(p,q)
            if p<=11:direct(p,q)
            ans.append(z)
            print(p,q,s,'zeros',z['zeros'],'/',z['trees'],'relativeL2',z['norms']['relativeL2']['value'],
                 'convL2',z['norms']['conventionalL2']['value'],'M',z['coefficientCapFloat'],flush=True)
        gzwrite(HERE/'split-profiles.json.gz',ans)
    for p in range(2,21):
        z=[r for r in ans if r['p']==p];k=min(z,key=lambda r:Q(r['norms']['conventionalL2']['exactPower']))
        j=min(z,key=lambda r:Q(r['coefficientCap']))
        assert k['q']==max(1,p//2) or Q(k['norms']['conventionalL2']['exactPower'])==Q(z[0]['norms']['conventionalL2']['exactPower'])
        print('best sampled split',p,'convL2 head',k['q'],'maxcoef head',j['q'])
if __name__=='__main__':main()
