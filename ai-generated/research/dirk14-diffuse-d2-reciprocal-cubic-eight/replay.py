#!/usr/bin/env python3
from fractions import Fraction as F
from math import prod
from flint import fmpq_poly, fmpq

O,I=F(0),F(1)
def P(cs):return fmpq_poly([fmpq(str(a))for a in cs])
Y=P([0,1])
def f(a):return F(str(a))
def ev(p,x):return f(p(fmpq(str(x))))
def hull(xs):return prod((Y-P([x])for x in xs),start=P([1]))
def fit(xs,ys):
    assert len(xs)==len(ys)
    h=P([0])
    for i,(x,y) in enumerate(zip(xs,ys)):
        p=hull([v for k,v in enumerate(xs)if k!=i])
        h+=p*fmpq(str(y/ev(p,x)))
    return h
def sca(xs,b):
    assert len(xs)==len(b)
    return [
        sum((u*v for u,v in zip(map(f,fit(xs,[F(k==n)for k in range(len(xs))]).coeffs()),b)),O)
        for n in range(len(xs))]
def dot(p,q):
    assert len(p)==len(q)
    return sum((u*v for u,v in zip(p,q)),O)
def head(first):
    assert len(first)==5
    B=hull(first)
    r6=f(B[1])/f(B[2])
    assert len(set([*first,r6,0]))==7
    xs=[O,*first,r6]
    phi=hull(xs[1:]);assert phi[2]==0
    q0=P([f(phi[0]),f(phi[1])])
    M=P([f(phi[3]),f(phi[4]),f(phi[5]),1])
    assert phi==Y**3*M+q0
    cc=lambda x:-x**4/ev(q0,x)
    assert all(ev(q0,x) and ev(M,x) for x in xs[1:])
    ps={0:P([0]),1:P([0]),2:-q0/6}
    A=[[O],[I/2,I/2]]
    def targ(j,x):return x**(j+1)/(j+1)+cc(x)*ev(ps[j],x)
    def row(i):
        yi=xs[i]
        A.append(sca(xs[:i+1],[targ(j,yi)for j in range(i+1)]))
    def defects(j):
        return [(dot(row,[x**j for x in xs[:i+1]])-xs[i]**(j+1)/(j+1))/cc(xs[i])
                for i,row in enumerate(A)if i]
    row(2)
    ps[3]=q0*fit(xs[1:3],[d/ev(q0,x)for x,d in zip(xs[1:3],defects(3))])
    row(3)
    for j in range(4,7):
        ps[j]=fit(xs[1:j],defects(j))
        if j!=6:row(j)
    assert ps[4]%q0==P([0])
    row(6)
    return xs,phi,q0,M,cc,ps,A,targ

def finish(first,y):
    xs,ph,q0,M,cc,ps,A,targ=head(first)
    assert y and y not in xs and ev(q0,y)
    old=xs[:];xs.append(y)
    gamma=y/2
    A.append(sca(old,[targ(j,y)-gamma*y**j for j in range(7)])+[gamma])
    eta=F(3,7)
    ww=[F(n)for n in (1,-2,3,-4,5,-6,7,-8)]
    raw=[[eta*ww[i]*a/ww[j] for j,a in enumerate(row)]+[O]*(7-i)
         for i,row in enumerate(A)]
    assert all(a==0 for i,row in enumerate(raw)for a in row[i+1:])
    assert cc(y)*ev(M,y)-y and len(set(xs))==8
    act=lambda v:[dot(a,v)/eta for a in raw]
    for j in range(7):
        assert act([b*x**j for b,x in zip(ww,xs)])==[b*targ(j,x)for b,x in zip(ww,xs)]
    def arr(q):return [b*cc(x)*ev(q,x)for b,x in zip(ww,xs)]
    def R(q,k):
        out=act(arr(q))
        assert out[0]==0
        poly=fit(xs[1:],[v/(b*cc(x))for v,b,x in zip(out[1:],ww[1:],xs[1:])])
        assert poly.degree()<=k
        assert out==arr(poly)
        return poly
    H=R(ps[2],2)-ps[2]/2
    rr=-f(q0[0])/f(q0[1])
    assert ev(H,rr)==ev(ps[3],rr)==0
    S=R(Y*ps[2],3)
    assert ev(S,rr)!=0
    for p in [ps[2],Y*ps[2],ps[3],H]:R(p,3)
    for j in range(4):R(Y**j,4)
    q2=(Y**2*q0) % M
    r=fit(old,[cc(x)*ev(q2,x)for x in old])
    assert cc(y)*ev(q2,y)!=ev(r,y)
    return xs,ph,M,q0,H,rr,S,ps[6]
if __name__=="__main__":
    xs,ph,M,q0,H,rr,S,p6=finish([I,F(1,2),F(-1,3),F(-3),F(-2)],F(5,4))
    assert xs==list(map(F,("0","1","1/2","-1/3","-3","-2","-5/41","5/4")))
    assert q0==P([F(5,41),F(271,246)]) and rr==F(-30,271)
    assert M==P([F(-838,123),F(26,41),F(973,246),1])
    assert S.degree()==3 and H.degree()==2 and p6.degree()==4
    print("Eight exact reciprocal-cubic diffuse rows, all live and distinct, with a nonzero eighth self and an independent eighth input pivot.")
    print("All 56 actual scalar compares, four grade-ten and four grade-nine raw incoming families passed.")
    print("True grade-ten rank two, true grade-nine rank four; sample signed weights only, no scalar attachment or full ordinary tableau.")
