#!/usr/bin/env python3
"""Exact real next return, kept separate from the literal delayed eight."""
from contextlib import redirect_stdout
from hashlib import sha256
from importlib.util import module_from_spec,spec_from_file_location
from io import StringIO
from pathlib import Path
from sympy import Poly, QQ, Rational as Q

P=Path(__file__).resolve().parents[1]/"dirk14-two-pair-delayed-actual-eighth"
B=P/"SHA256SUMS"
assert sha256(B.read_bytes()).hexdigest()=="78f04848f2d6506e883fcb2a7d64ebd00391789c35c13bcd6bf66e27ae27f225"
for ln in B.read_text().splitlines():
    a,f=ln.split(maxsplit=1)
    assert sha256((P/f).read_bytes()).hexdigest()==a
s=spec_from_file_location("literal_eight",P/"replay.py")
L=module_from_spec(s);s.loader.exec_module(L)
y=Q(6,5)
def shape():
    with redirect_stdout(StringIO()):L.shape()
    X,p,N=L.x,L.p5,L.N
    inv=p.exquo(X).invert(N.exquo(X))
    K=[]
    for j in range(3):
        q,r=(X**j*p).div(N)
        J=r.integrate()
        U=(J.exquo(X)*inv).rem(N.exquo(X))
        B=(J-p*U).exquo(N)
        K.append((q,r,U,B))
    assert [a[2].degree()for a in K]==[2,2,3]
    q,r,U,B=[[a[j]for a in K]for j in range(4)]
    assert all(p.eval(1)==0 for p in U)
    assert q[1].as_expr()==L.e0
    assert N.eval(y) and y!=1
    tau=Q(1,15)
    coef=tau*(y-1)+U[0].eval(y)-U[1].eval(y)
    assert coef==Q(5953,66300)
    e=-(tau*q[1].eval(y)+B[1].eval(y)-B[0].eval(y))/coef
    assert e==Q(19321344,1970443)
    F=[
      tau*((y**j-1)*e+q[j].eval(y))+(U[0].eval(y)-U[j].eval(y))*e+B[j].eval(y)-B[0].eval(y)
      for j in (1,2)]
    assert F==[0,0]
    h=p.eval(y)+e*N.eval(y)
    sigma=(U[0].eval(y)*e-B[0].eval(y)-tau*e)*N.eval(y)
    assert h==Q(-21216,26044375)
    assert sigma==Q(4948683272,1077586015625)
    print("Exact independent original returning equations at y=6/5, with live self 1/15, height and marked split contribution.")
    return h,tau,sigma

def actual(orient,multiple,data):
    h,t,sigma=data
    with redirect_stdout(StringIO()):Q8=L.physical(orient,multiple)
    n,Z,I=Q8.n,Q8.Z,Q8.I
    Y=Q8.YS+[I]
    H=Q8.hs+[2*Q8.gamma*n(h)]
    G=Q8.g+[n(Q(-1,6))]
    assert Y[1]==Y[-1]==I and Y[6]==Y[7]!=I and len(set(Y))==7
    assert all(H[2:]) and H[6]!=H[7] and H[1]!=H[-1]
    assert Q8.alpha*n(y)==I
    tau=Q8.alpha*n(t)
    assert tau==n(Q(1,18))
    F=[[v**j for v in Y]for j in range(6)]+[G]+[
       [v**j*w for v,w in zip(Y,H)]for j in range(3)]
    want=Q8.tar(Y[-1],G[-1],H[-1])
    row=Q8.lin([R[:-1]for R in F[:8]],[q-tau*R[-1]for q,R in zip(want[:8],F[:8])])+[tau]
    assert len(row)==9
    assert row[7] and row[7]*(H[7]-H[6])==2*Q8.alpha*Q8.gamma*n(sigma)
    for j,a in enumerate([*Q8.A,row]):
        assert [Q8.dot(a,R)for R in F]==Q8.tar(Y[j],G[j],H[j])
    print("Original next orientation %+d, height multiple %d: all 90 literal reads, two distinct physical pairs, nonzero return self and split tap."%(orient,multiple))

if __name__=="__main__":
    P=shape()
    actual(1,2,P)
    actual(-1,2,P)
    actual(1,3,P)
