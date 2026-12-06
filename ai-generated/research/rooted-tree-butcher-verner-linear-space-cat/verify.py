#!/usr/bin/env python3
import sys
from functools import lru_cache

def generate(n,visit,descending=False,count_prefixes=False):
    """Visit mutable split code; no allocation or copying per output."""
    assert n>=1
    w=[0]*(n-1)
    cont=[-1]*(n-1)
    nodes=1 if count_prefixes else 0
    def dfs(i,m,cap,pending,src,until):
        nonlocal nodes
        assert m>=2
        hi=min(m-1,cap)
        lo=1 if src<0 else w[src]
        assert 1<=lo<=hi
        choices=range(hi,lo-1,-1) if descending else range(lo,hi+1)
        for q in choices:
            if count_prefixes:nodes+=1
            w[i]=q
            if src>=0 and q==lo and i+1<until:
                src2,until2=src+1,until
            else:
                src2,until2=-1,-1
            l=m-q
            if l>1:
                if q>1:
                    cont[i]=pending
                    newpending=i
                else:newpending=pending
                dfs(i+1,l,q,newpending,src2,until2)
            elif q>1:
                dfs(i+1,q,q-1,pending,src2,until2)
            elif pending>=0:
                r=w[pending]
                assert r>1
                if w[pending+1]==r:
                    local=i+1-(r-1)
                    if src2<0:
                        src2,until2=local,i+1+(r-1)
                dfs(i+1,r,r-1,cont[pending],src2,until2)
            else:
                assert i+1==n-1 and src2<0
                visit(w)
    if n==1:visit(w)
    else:dfs(0,n,n-1,-1,-1,-1)
    return nodes

# Independent Kvaerno-Verner decomposition enumeration and explicit tuple codes.
def reference(N):
    catalog=[[],[()]]
    rank={():1}
    code={():()}
    for n in range(1,N+1):
        if n>1:
            g=[]
            for l in range(n-1,0,-1):
                q=n-l
                for L in catalog[l]:
                    for R in catalog[q]:
                        if not L or rank[L[-1]]<=rank[R]:
                            t=L+(R,)
                            assert t not in rank
                            rank[t]=len(rank)+1
                            code[t]=(q,)+code[L]+code[R]
                            g.append(t)
            catalog.append(g)
        out=[code[t] for t in catalog[n]]
        assert out==sorted(out) and len(set(out))==len(out)
        yield out

def main(N):
    for n,expect in enumerate(reference(N),1):
        for desc in (False,True):
            idx=0
            def visit(w):
                nonlocal idx
                assert tuple(w)==expect[-1-idx if desc else idx],(n,idx,w,expect[-1-idx if desc else idx])
                idx+=1
            p=generate(n,visit,desc,True)
            assert idx==len(expect)
            if not desc:p0=p
            else:assert p==p0
        print(n,len(expect),p,round(p/len(expect),6),flush=True)
if __name__=="__main__": main(int(sys.argv[1]))
