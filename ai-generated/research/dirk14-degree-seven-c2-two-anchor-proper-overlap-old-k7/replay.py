#!/usr/bin/env python3
"""Actual degree-seven old contact after the one-proper-overlap scalar lift."""
import runpy
from hashlib import sha256
from pathlib import Path
from itertools import permutations
from fractions import Fraction as F
base=Path(__file__).resolve().parent.parent/"dirk14-degree-seven-c2-two-anchor-shared-endpoint-old"/"replay.py"
assert sha256(base.read_bytes()).hexdigest()=="98b0cfa755f3147d1d674d81da4e2dfd33fc20be934d12e396d972bcf4c5121f"
env=runpy.run_path(base)
globals().update({k:v for k,v in env.items()if not k.startswith("__")})
c0=X0[9]
p1=y
r7a=lambda i:evalcoef(old.dot(d["rows"][i],[q**7 for q in d["X"]])-d["X"][i]**8/old.co(8),r11+r14)
eta0=r7a(7)
v0=r7a(9)
v1=sum(u*X0[i]**7 for u,i in zip(w,idx1+[10]))-y**8/8
L5=p((1-t)*jacobi(5,1,1,2*t-1)/2)
L6=Lam.exquo(X)
assert L6.eval(0)==-7 and L6.integrate().eval(1)==-Q(1,8)
assert L5.integrate().eval(1)-L5.eval(0)/56==-Q(1,56)
assert all((X**i*L5).integrate().eval(1)==0 for i in range(1,6))
assert all((X**i*L6).integrate().eval(1)==0 for i in range(1,7))
rhs0=(v0-eta0*ev_ball(L5,1-c0))/ev_ball(L6,1-c0)
rhs1=(v1-eta0*ev_ball(L5,1-p1))/ev_ball(L6,1-p1)
slope=(rhs1-rhs0)/(p1-c0)
r6_poly=-X*p(jacobi(6,1,1,2*t-1))
r7p=p((1-t)*jacobi(5,1,1,2*t-1)/2)
J7=J(X**2*C)
c4=evalcoef(sc(C.nth(4)),r11)
rd,rm=A(F(15,16)),A(F(825,401408))
def detA(M):
    n=len(M); a=A(0)
    for s in permutations(range(n)):
        v=A(1)
        for i,j in enumerate(s):v*=M[i][j]
        a+=(-v if sum(s[i]>s[j] for i in range(n)for j in range(i+1,n))%2 else v)
    return a
def cols(u,qdelta):
    c=ev_ball(C,u)
    d=(u-1)*qdelta
    return [c,d,u*(121*c+65*d),u*c,u*u*c]
fixed=[cols(rd,rm-ev_ball(P,rd)),cols(c0,-ev_ball(P,c0)),cols(p1,-ev_ball(P,p1))]
def constraint(x):
    rho=xi*ev_ball(r6_poly,x)
    r7target=eta0*ev_ball(L5,1-x)+(rhs0+slope*(x-c0))*ev_ball(L6,1-x)
    rhs=[ev_ball(Jc,x),ev_ball(I-T,x),ev_ball(121*Rho-65*S,x),
         ev_ball(Rho,x)+rho,ev_ball(J7,x)+c4*rho+r7target]
    M=list(zip(*fixed,cols(x,-ev_ball(P,x)),rhs))
    g=detA(M)
    den=detA([list(r[:4])for r in M[:4]])
    return g,den
def cert():
    lo,hi=F(79,100),F(4,5)
    f0,b0=map(sign,constraint(A(lo))); f1,b1=map(sign,constraint(A(hi)))
    assert f0*f1==-1 and b0==b1!=0
    for _ in range(72):
        z=(lo+hi)/2; sg=sign(constraint(A(z))[0]); assert sg
        if sg==f0:lo=z
        else:hi=z
    xx=ball(lo,hi)
    Sc=1-xx
    tc=3*Sc
    assert Sc>A(F(1,5)) and Sc<A(F(21,100)) and tc>A(F(3,5)) and tc<A(F(63,100))
    assert all(sign(xx-u)!=0 for u in X0[:11])
    assert all(sign(tc-(1-u))!=0 for u in [X0[0],X0[7],X0[9],y,xx])
    assert sign(constraint(xx)[1])!=0
    assert all(sign(ev_ball(L6,1-u))!=0 for u in [c0,p1,xx])
    # The derivative has contributions only from the variable column and RHS.
    vx,vl=ev_ball(P,xx),ev_ball(C,xx)
    dvx,dvl=ev_ball(P.diff(),xx),ev_ball(C.diff(),xx)
    b=-(xx-1)*vx; db=-vx-(xx-1)*dvx
    col0=cols(xx,-vx)
    col1=[dvl,db,121*vl+65*b+xx*(121*dvl+65*db),
          vl+xx*dvl,2*xx*vl+xx*xx*dvl]
    rho=xi*ev_ball(r6_poly,xx)
    drho=xi*ev_ball(r6_poly.diff(),xx)
    fc=rhs0+slope*(xx-c0)
    g7t=eta0*ev_ball(L5,1-xx)+fc*ev_ball(L6,1-xx)
    dg7t=-eta0*ev_ball(L5.diff(),1-xx)+slope*ev_ball(L6,1-xx)-fc*ev_ball(L6.diff(),1-xx)
    r0=[ev_ball(Jc,xx),ev_ball(I-T,xx),ev_ball(121*Rho-65*S,xx),
        ev_ball(Rho,xx)+rho,ev_ball(J7,xx)+c4*rho+g7t]
    r1=[vl,(1-xx)*vx,121*xx*vl-65*xx*(xx-1)*vx,
        xx*vl+drho,xx*xx*vl+c4*drho+dg7t]
    assert sign(detA(list(zip(*fixed,col1,r0)))+detA(list(zip(*fixed,col0,r1))))!=0
    mov=augmented_row(xx,idx1+[10],True)
    assert sign(mov[-2])!=0
    X1=X0[:11]+[xx]
    features=[[c**i for i in range(8)]+[h,c*h,q,c*q] for c,h,q in zip(X1,h0,q0)]
    assert len(gauss(features,None))==12
    # Fixed c=7/8 was not a solution and has no scalar-pivotal explanation.
    gg,dd=constraint(A(F(7,8)))
    assert sign(gg)*sign(dd)!=0
    print("actual affine seventh-moment closure: fixed c=7/8 excluded")
    print("moved pure row: isolated in 79/100<c<4/5, live 4 and 10 pivots")
    print("both old high moments remain paid; true Jacobi5+Jacobi6 contact and rank12")
    print("candidate shared proper s>1/5 and first off 3s distinct from all old copy clocks")
    return locals()
if __name__=="__main__":
    cert()
