#!/usr/bin/env python3
"""Canonical degree-word generation, and independent exhaustive reference."""
import sys
from functools import lru_cache
def generate(n,visit,descending=True):
    assert n>=1
    D=[];rem=[0]*n;after=[(-1,-1)]*n
    count=0
    def dfs(p,s,j,e,S):
        nonlocal count
        count+=1
        i=len(D)
        if p==-1 and i:
            if i==n:visit(D)
            return
        if j==-1 and s!=-1:
            j=s;e=i-1
        m=n-1-S
        if j!=-1:m=min(m,D[j])
        for d in (range(m,-1,-1) if descending else range(m+1)):
            D.append(d);rem[i]=d
            if p==-1:after[i]=(-1,-1)
            else:
                rem[p]-=1
                after[i]=(p,i) if rem[p]>0 else after[p]
            j2,e2=j,e
            if j!=-1:
                if d<D[j] or j==e:j2=e2=-1
                else:j2=j+1
            if d:dfs(i,-1,j2,e2,S+d)
            else:
                q,t=after[i]
                dfs(q,t,j2,e2,S+d)
            if p!=-1:rem[p]+=1
            D.pop()
    dfs(-1,-1,-1,-1,0)
    return count

def reference(N):
    catalog=[[],[(0,)]]
    for n in range(1,N+1):
        if n>1:
            pool=sorted((t for g in catalog[1:] for t in g),key=lambda t:(len(t),t))
            def forests(m,k):
                if m==0:
                    yield ()
                    return
                for i in range(k,len(pool)):
                    t=pool[i]
                    if len(t)>m:break
                    for f in forests(m-len(t),i):yield (t,)+f
            catalog.append(sorted(((len(f),)+tuple(v for t in sorted(f,reverse=True) for v in t) for f in forests(n-1,0)),reverse=True))
        yield catalog[n]

def main(N):
    for n,expect in enumerate(reference(N),1):
        assert len(expect)==len(set(expect))
        for d in (True,False):
            i=0
            def visit(w):
                nonlocal i
                assert tuple(w)==expect[i if d else len(expect)-1-i],(n,i,w)
                i+=1
            c=generate(n,visit,d)
            assert i==len(expect)
            if d:c0=c
            else:assert c==c0
        print(n,len(expect),c,round(c/len(expect),6),flush=True)
if __name__=="__main__":main(int(sys.argv[1]) if len(sys.argv)>1 else 16)
