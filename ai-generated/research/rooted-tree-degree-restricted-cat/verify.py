#!/usr/bin/env python3
"""Restricted canonical degree words; independent filtering checks."""
from pathlib import Path
import importlib.util
import sys
src=Path(__file__).resolve().parent.parent/'rooted-tree-canonical-degree-linear-space-cat'/'verify.py'
spec=importlib.util.spec_from_file_location('original',src)
original=importlib.util.module_from_spec(spec);spec.loader.exec_module(original)

def generate(n,cap,nonautonomous,descending,visit):
    assert n>=1 and cap>=2
    D=[];rem=[0]*n;after=[(-1,-1)]*n;used=[0]*n
    count=0
    def dfs(p,s,j,e,S):
        nonlocal count
        count+=1;i=len(D)
        if p==-1 and i:
            if i==n:visit(D)
            return
        if j==-1 and s!=-1:j=s;e=i-1
        m=n-1-S
        if j!=-1:m=min(m,D[j])
        if nonautonomous:
            if p!=-1 and used[p]==cap:m=0
        else:m=min(m,cap)
        for d in (range(m,-1,-1) if descending else range(m+1)):
            D.append(d);rem[i]=d;used[i]=0
            if p==-1:after[i]=(-1,-1)
            else:
                rem[p]-=1;used[p]+=bool(d)
                after[i]=(p,i) if rem[p]>0 else after[p]
            j2,e2=j,e
            if j!=-1:
                if d<D[j] or j==e:j2=e2=-1
                else:j2=j+1
            if d:dfs(i,-1,j2,e2,S+d)
            else:
                q,t=after[i];dfs(q,t,j2,e2,S+d)
            if p!=-1:rem[p]+=1;used[p]-=bool(d)
            D.pop()
    dfs(-1,-1,-1,-1,0)
    return count

def allowed(word,cap,nonautonomous):
    if not nonautonomous:return max(word)<=cap
    def parse(i):
        k=word[i];pos=i+1;nonleaf=0;ok=True
        for _ in range(k):
            nonleaf+=word[pos]>0
            pos,child_ok=parse(pos);ok=ok and child_ok
        return pos,ok and nonleaf<=cap
    pos,ok=parse(0);assert pos==len(word);return ok

def affine(n,desc,visit):
    D=[0]*n;count=0
    def go(i,r):
        nonlocal count
        count+=1
        if r==0:visit(D);return
        for d in (range(r,0,-1) if desc else range(1,r+1)):
            D[i]=d;go(i+1,r-d)
        D[i]=0
    go(0,n-1);return count

def main(N):
    for n,catalog in enumerate(original.reference(N),1):
        for nonauto in [False,True]:
            for cap in [2,3,4]:
                exp=[w for w in catalog if allowed(w,cap,nonauto)]
                for desc in [True,False]:
                    j=0
                    def visit(w):
                        nonlocal j
                        assert tuple(w)==exp[j if desc else len(exp)-1-j]
                        j+=1
                    c=generate(n,cap,nonauto,desc,visit);assert j==len(exp)
                    if desc:c0=c
                    else:assert c0==c
                if n>=12:print(n,'nonauto' if nonauto else 'auto',cap,len(exp),c)
        exp=[w for w in catalog if allowed(w,1,True)]
        for desc in [True,False]:
            j=0
            def visit(w):
                nonlocal j
                assert tuple(w)==exp[j if desc else len(exp)-1-j]
                j+=1
            c=affine(n,desc,visit);assert j==len(exp)==2**max(0,n-2)
        if n>=12:print(n,'affine',len(exp),c)
if __name__=='__main__':main(int(sys.argv[1]) if len(sys.argv)>1 else 15)
