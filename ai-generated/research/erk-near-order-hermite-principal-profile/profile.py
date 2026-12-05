#!/usr/bin/env python3
"""Exact principal residuals, terminal identities, and compact weighted enumeration."""
from pathlib import Path
import sys,json,math
from collections import defaultdict
from functools import cache
import gmpy2 as G
import sympy as S
Q=G.mpq;HERE=Path(__file__).resolve().parent
AN=HERE.parent/'erk-near-order-hermite-analytic-jet'
if not AN.exists():AN=HERE.parent/'hermite-analytic-jet'
sys.path.insert(0,str(AN))
from run_analytic import limit_table
from newton_map import extmod,rowmat,rowvec,q
from core import trees,fac,sym,size,gzwrite
from math import comb,factorial

@cache
def clocks(p,variant):
    r=(p-1)//2
    if p%2:
        return (Q(1,4) if variant=='original' else Q(1,2),)
    r=(p-2)//2;n=p+1
    return (Q(-1),Q(2)) if variant=='original' else (Q(r+1,n),Q(r+2,n))

@cache
def tableau(p,variant):
    a,*tail=clocks(p,variant);r=(p-1)//2 if p%2 else (p-2)//2
    ext=extmod()
    if p%2:
        A,b,_C,_e,_r,_s=ext.construct(p,S.Rational(str(a)))
        blocks=(r,1,r)
    else:
        d=tail[0];s=r+1;h=S.Rational(str(d-1))
        A,b,C,e=ext.tail_one_split(r,s,S.Rational(str(a)),S.Rational(str(d)))
        # From combined Newton basis, evaluate singleton d and Taylor coefficients
        # about clock 1. This lower triangular map is invertible for d != 1.
        T=S.eye(p);off=r+1
        for i in range(s):
            for j in range(s):T[off+i,off+j]=0
        T[off,off]=1
        for k in range(s-1):
            if not k:T[off+k+1,off]=1
            else:T[off+k+1,off+k]=1
            T[off+k+1,off+k+1]=-h
        A,b=T*A*T.inv(),b*T.inv();blocks=(r,1,1,r)
        assert b[r] and b[r+1] and b[-1]
    assert all(A[i,j]==0 for i in range(p)for j in range(i,p))
    aa,bb=rowmat(A),rowvec(b);ix=[];off=0
    for m in blocks:
        ix.extend((bi,off,k)for bi in (len({v[0]for v in ix}),)for k in range(m));off+=m
    one=tuple(Q(not k)for bi,off,k in ix)
    cc=tuple(sum((x*one[j]for j,x in row),Q(0))for row in aa)
    t=(aa,bb,tuple(ix),cc)
    if variant=='original':assert t==limit_table(p),(p,t)
    return t

class Algebra:
    def __init__(self,p,variant):
        self.p=p;self.A,self.b,self.ix,self.c=tableau(p,variant)
        self.one=tuple(Q(not k)for bi,off,k in self.ix)
        self.powers=[self.one]
        for n in range(1,p+2):self.powers.append(self.mult(self.powers[-1],self.c))
    def mult(self,v,w):
        return tuple(sum((v[off+j]*w[off+k-j]for j in range(k+1)),Q(0))for bi,off,k in self.ix)
    def av(self,v):return tuple(sum((a*v[j]for j,a in row),Q(0))for row in self.A)
    def bv(self,v):return sum((a*v[j]for j,a in self.b),Q(0))
    def plus(self,v,w,k=Q(1)):return tuple(a+k*b for a,b in zip(v,w))
    def scale(self,v,k):return tuple(k*a for a in v)

def seriesmul(a,b,r):
    return [sum((a[j]*b[i-j]for j in range(i+1)if j<len(a)and i-j<len(b)),Q(0))for i in range(r)]
def inv(a,r):
    assert a[0]
    b=[1/a[0]]
    for i in range(1,r):
        b.append(-sum((a[j]*b[i-j]for j in range(1,i+1)if j<len(a)),Q(0))/a[0])
    return b

def terminal(p,variant):
    A=Algebra(p,variant);r=(p-1)//2 if p%2 else (p-2)//2;n=p+1
    c=A.powers;b=A.bv;v=A.av;mul=A.mult
    # Independent simplifying-assumption replay in the separate factor algebra.
    for j in range(p):assert b(c[j])==Q(1,j+1)
    for j in range(r):assert v(c[j])==A.scale(c[j+1],Q(1,j+1))
    for k in range(1,r+1):
        for j in range(p):
            e=tuple(Q(i==j)for i in range(p))
            assert b(mul(c[k-1],v(e)))==(b(e)-b(mul(c[k],e)))/k,(p,k,j)
    if p%2==0:assert b(mul(c[r],v(c[r])))==(b(c[r])-b(c[2*r+1]))/(r+1)
    ec=Q((-1)**(r+1),comb(p,r))
    a,*tail=clocks(p,variant)
    e0=n*b(c[p])-1
    if p%2:
        assert n*(r+1)*b(mul(c[r],v(c[r])))-1==ec
        assert e0==(1-2*a)*ec
        return dict(small=e0,chain=ec)
    d=tail[0];ac=v(c[r]);ac1=v(c[r+1]);aac=v(ac)
    e10=n*(r+1)*b(mul(c[r+1],ac))-1
    e20=n*(r+2)*b(mul(c[r],ac1))-1
    e11=n*(r+1)**2*b(mul(ac,ac))-1
    assert n*(r+1)*(r+2)*b(mul(c[r],aac))-1==ec
    assert e0/ec==1-Q(n,r+2)*(a+d-2*a*d)
    assert e10/ec==1-Q(n,r+2)*d
    assert e20/ec==1-Q(n,r+1)*a
    # Independent dual-quadrature evaluation of the two-large-child square.
    qv=A.plus(ac,c[r+1],-Q(1,r+1))
    assert not any(qv[:r])
    for j in range(r+1):assert not b(mul(qv,c[j]))
    B0=Q(factorial(r)**2,factorial(2*r+1));lam=(-1)**(r+1)*a*(Q(1,2)-d)*B0/(r+1)
    assert lam==b(mul(c[r+1],qv))
    bb=[Q(0)]*p
    for j,x in A.b:bb[j]=x
    Da=(a-d)*(a-1)**r;Dd=(d-a)*(d-1)**r
    Fa=inv([(1-a)*(1-d),2-a-d,Q(1)],r);B=list(reversed(bb[-r:]))
    qtail=seriesmul(Fa,inv(B,r),r)
    assert tuple(lam*x for x in qtail)==qv[-r:]
    assert qv[r]==lam/(bb[r]*Da) and qv[r+1]==lam/(bb[r+1]*Dd)
    square=lam*lam*(1/(bb[r]*Da*Da)+1/(bb[r+1]*Dd*Dd)+seriesmul(Fa,qtail,r)[-1])
    assert square==b(mul(qv,qv))
    assert e11==2*e10-e0+n*(r+1)**2*square
    return dict(small=e0,one=e10,oneSmall=e20,chain=ec,double=e11)

def predicted(t,p,terms):
    r=(p-1)//2 if p%2 else (p-2)//2;n=p+1
    factor=Q(1)
    while t:
        large=[u for u in t if size(u)>r]
        if not large:return factor*terms['small']
        if len(large)==2:
            assert not p%2 and len(t)==2 and all(size(u)==r+1 for u in large)
            return factor*terms['double']
        assert len(large)==1
        u=large[0];m=size(u)
        if m==r+1:return factor*terms['chain' if p%2 else 'one']
        if p%2==0 and m==r+2:
            return factor*terms['chain' if any(size(ch)>r for ch in u) else 'oneSmall']
        factor*=-Q(m,n-m);t=u
    return factor*terms['small']

def plus_hist(h,key,values):
    count,w,w2,mx=values
    if not count:return
    if key in h:
        c,a,b,z=h[key];h[key]=(c+count,a+w,b+w2,max(z,mx))
    else:h[key]=values

@cache
def small_forests(r,n):
    """Weighted generating functions for multisets of children of grade<=r."""
    F0=[1]+[0]*(n-1);F1=[Q(1)]+[Q(0)]*(n-1);F2=F1.copy();FM=F1.copy()
    for k in range(1,r+1):
        for t in trees(k):
            w=Q(1,fac(t)*sym(t));g=[w**m/factorial(m)for m in range((n-1)//k+1)]
            A0=[0]*n;A1=[Q(0)]*n;A2=A1.copy();AM=A1.copy()
            for j in range(n):
                for m in range(j//k+1):
                    l=j-m*k
                    A0[j]+=F0[l]
                    A1[j]+=F1[l]*g[m]
                    A2[j]+=F2[l]*g[m]**2
                    AM[j]=max(AM[j],FM[l]*g[m])
            F0,F1,F2,FM=A0,A1,A2,AM
    return tuple((F0[i],F1[i],F2[i],FM[i])for i in range(n))

def combine(x,y,k):
    return x[0]*y[0],x[1]*y[1]/k,x[2]*y[2]/(k*k),x[3]*y[3]/k
def tree_stats(x,k):return x[0],x[1]/k,x[2]/(k*k),x[3]/k

def histogram(p,terms):
    """No enumeration of grade p+1: recur on the unique heavy child."""
    r=(p-1)//2 if p%2 else (p-2)//2;n=p+1;F=small_forests(r,n)
    W=tree_stats(F[r],r+1)
    # Verify the small grade that can appear twice. Its children are all small.
    ww=sorted((Q(1,fac(t)*sym(t))for t in trees(r+1)),reverse=True)
    assert W==(len(ww),sum(ww),sum(x*x for x in ww),max(ww))
    double=(W[0]*(W[0]+1)//2,W[1]**2/2,
        (W[2]**2-sum(x**4 for x in ww))/2+sum(x**4 for x in ww)/4,
        max(ww[0]*ww[1],ww[0]**2/2))
    small_big=tree_stats(F[r+1],r+2)
    unary_big=tree_stats(W,r+2)
    @cache
    def hist(k):
        H={}
        plus_hist(H,terms['small'],tree_stats(F[k-1],k))
        if k>=r+2:
            plus_hist(H,terms['chain'if p%2 else 'one'],combine(W,F[k-r-2],k))
        if p%2==0 and k>=r+3:
            plus_hist(H,terms['oneSmall'],combine(small_big,F[k-r-3],k))
            plus_hist(H,terms['chain'],combine(unary_big,F[k-r-3],k))
        if p%2==0 and k==n:plus_hist(H,terms['double'],tree_stats(double,k))
        for m in range(r+2 if p%2 else r+3,k):
            for R,z in hist(m).items():plus_hist(H,-Q(m,n-m)*R,combine(z,F[k-m-1],k))
        return H
    return hist(n)

def direct(p,variant,terms):
    A=Algebra(p,variant)
    @cache
    def av(t):return A.av(phi(t))
    @cache
    def phi(t):
        z=A.one
        for ch in t:z=A.mult(z,av(ch))
        return z
    for n in range(1,p+1):
        assert all(fac(t)*A.bv(phi(t))==1 for t in trees(n))
    h={}
    for t in trees(p+1):
        R=fac(t)*A.bv(phi(t))-1;assert R==predicted(t,p,terms),(p,variant,t,R)
        w=Q(1,fac(t)*sym(t))
        plus_hist(h,R,(1,w,w*w,w))
    return h

def summarize(p,variant,terms,H):
    T=sum(x[0]for x in H.values());d1=sum(x[1]for x in H.values());d2=sum(x[2]for x in H.values())
    dm=max(x[3]for x in H.values())
    n1=sum(abs(k)*x[0]for k,x in H.items())/T;n2=sum(k*k*x[0]for k,x in H.items())/T
    c1=sum(abs(k)*x[1]for k,x in H.items())/d1;c2=sum(k*k*x[2]for k,x in H.items())/d2
    m=max(map(abs,H));cm=max(abs(k)*x[3]for k,x in H.items())/dm
    f=lambda x:float(x)
    assert d1==Q(1,p+1) # scalar f=e^x, exact y=-log(1-h), all elementary differentials at 0 equal 1
    return dict(p=p,variant=variant,clocks=list(map(str,clocks(p,variant))),terminals={k:str(v)for k,v in terms.items()},
        count=T,distinct=len(H),positive=sum(x[0]for k,x in H.items()if k>0),negative=sum(x[0]for k,x in H.items()if k<0),
        zero=H.get(Q(0),(0,))[0],coordinateNoWorse=sum(x[0]for k,x in H.items()if abs(k)<=1),
        relative=dict(L1=f(n1),L2=math.sqrt(f(n2)),Linf=f(m),LinfExact=str(m)),
        conventional=dict(L1=f(c1),L2=math.sqrt(f(c2)),Linf=f(cm)),
        totalConventionalWeight=str(d1),totalConventionalWeightSquare=str(d2),maxConventionalWeight=str(dm))

def main():
    ans=[]
    for p in range(5,21):
        for variant in ('original','centered'):
            terms=terminal(p,variant);H=histogram(p,terms)
            if p<=12:assert H==direct(p,variant,terms),(p,variant,'histogram mismatch')
            x=summarize(p,variant,terms,H)
            if variant=='centered':assert x['coordinateNoWorse']==x['count'],(p,x)
            ans.append(x)
            print(p,variant,'trees',x['count'],'zeros',x['zero'],'relative',x['relative'],'conv',x['conventional'],flush=True)
            gzwrite(HERE/'profiles.json.gz',ans)
if __name__=='__main__':main()
