#!/usr/bin/env python3
"""Projective complete-splitting criterion with exact finite Hensel cylinders."""
from math import comb,gcd
from itertools import product
from fractions import Fraction as Q
from pathlib import Path
from collections import Counter
import argparse,sys
sys.path.insert(0,sys.argv[1])
import replay as O

def shift(F,r,p):
    return [p**i*sum(comb(j,i)*a*r**(j-i) for j,a in enumerate(F) if j>=i) for i in range(len(F))]
def disc(u):
    d,c,b,a=u
    return b*b*c*c-4*a*c*c*c-4*b*b*b*d-27*a*a*d*d+18*a*b*c*d
def v(p,n):
    if not n:return 1000
    e=0
    while n%p==0:n//=p;e+=1
    return e
def norm(F,p):
    e=min(v(p,a)for a in F)
    g=p**e
    return [a//g for a in F],e

def groups(F,p):
    x=[a%p for a in F]
    assert any(x)
    d=len(x)-1
    while x[-1]==0:x.pop()
    inf=d+1-len(x)
    out=[]
    for r in range(p):
        n=0
        while len(x)>1:
            q=x[:];N=len(x)-1
            for i in range(N-1,-1,-1):q[i]=(x[i]+r*q[i+1])%p
            if q[0]:break
            x=q[1:];n+=1
        if n:out.append((r,n))
    return out,inf,len(x)-1

def projective(F,p,max_depth=32,trace=None):
    def printt(*args):
        if trace is not None:trace.append(args)
    G,e=norm(F,p);gr,inf,res=groups(G,p)
    printt("initial",e,[a%p for a in G],gr,inf,res)
    if res:return False
    def inside(H,target,path):
        T,e=norm(H,p);g,i,res=groups(T,p)
        printt("branch",path,e,[a%p for a in T],g,i,res,target)
        if res or sum(n for _,n in g)!=target:return False
        if len(path)>max_depth:return None
        unknown=False
        for r,m in g:
            if m==1:continue
            x=inside(shift(T,r,p),m,path+(r,))
            if x is False:return False
            if x is None:unknown=True
        return None if unknown else True
    isunknown=False
    for r,n in gr + [('inf',inf)]:
        if n<=1:continue
        T=shift(G,r,p) if r!='inf' else shift(G[::-1],0,p)
        x=inside(T,n,(r,))
        if x is False:return False
        if x is None:isunknown=True
    return None if isunknown else True

def calc(c,f):
    cn,cd=c.numerator,c.denominator
    fn,fd=f.numerator,f.denominator
    a=[cn**i*cd**(8-i)for i in range(9)]
    b=[fd*fd,fn*fd,fn*fn]
    U=[sum(row[i][j]*a[i]*b[j]for i in range(9)for j in range(3))for row in O.coef]
    g=abs(gcd(*U));return [x//g for x in U] if g else U

def sprint(N):
    vals=sorted({Q(a,d)for d in range(1,N+1)for a in range(-N,N+1) if gcd(abs(a),d)==1},
         key=lambda x:(max(abs(x.numerator),x.denominator),x.denominator,x.numerator))
    ps=[5,7,11,13,17,19,23,29,31]
    C=Counter();seen=set();new=[];q23=[]
    for c in vals:
        if c in (0,1) or c.denominator%2 and (v(2,c.numerator)==2 or v(2,c.numerator)>=4):continue
        tag=v(2,c.numerator)-v(2,c.denominator)
        for f in vals:
            if f in (0,1,c):continue
            z=calc(c,f)
            if not z[3] or not disc(z):continue
            C['total']+=1
            if projective(z,2) is not True:continue
            C['split2']+=1;C['tag'+str(tag)]+=1
            if tag not in seen:
                print("new exact Q2 outer branch",tag,c,f,z,flush=True)
                seen.add(tag);new.append((c,f,z))
            if projective(z,3) is not True:continue
            C['split23']+=1
            q23.append((c,f,z))
            if all(O.split3([x%p for x in z],p)for p in ps):
                print("joint 2/3 and further finite survivor",c,f,z,flush=True)
                C['later']+=1
    print("height bound",N,dict(C),flush=True)
    for c,f,z in q23[:12]:print("split in Q2 and Q3",c,f,z,flush=True)
    return q23
if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("script_dir")
    p.add_argument("--height",type=int,default=12)
    p.add_argument("--report",type=Path)
    a=p.parse_args()
    v3=sprint(a.height)
    if a.report:a.report.write_text("\n".join(f"{c} {f} {' '.join(map(str,z))}"for c,f,z in v3)+"\n")
