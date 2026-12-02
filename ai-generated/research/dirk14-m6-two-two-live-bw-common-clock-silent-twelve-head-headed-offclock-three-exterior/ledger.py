#!/usr/bin/env python3
"""Exact arithmetic for the genuine two-physical-amplitude formal pair."""
from fractions import Fraction as Q
from itertools import product
from sys import argv
direct=argv[1]=="direct"

def ev(p,x):
    if direct:return sum((t*x**i for i,t in enumerate(p)),Q(0))
    a=Q(0)
    for t in p[::-1]:a=a*x+t
    return a

def J(p):return (Q(0),)+tuple(x/(i+1) for i,x in enumerate(p))

phi=(Q(0),Q(0),Q(1,10),Q(-1,3),Q(1,4))
jp=J(J(phi)); j3=J(jp)
assert ev(j3,Q(1))==Q(1,12600) and ev(phi,Q(1))==Q(1,60)
for x in (Q(-5,3),Q(0),Q(2,7),Q(4,5),Q(1),Q(15,13),Q(9,7)):
    assert ev(jp,x)==x**4*(x-1)**2/120
t=ev(j3,Q(1))/ev(phi,Q(1))
assert t==Q(1,210)
nr=0
for f,by in product((Q(0),Q(-5,3),Q(7,11)),(Q(3,7),Q(-13,17))):
    assert f!=ev(phi,Q(1)) and by
    assert -by*ev(j3,Q(1))+by*f*t==by*(f-ev(phi,Q(1)))/210!=0
    nr+=1
print(f"{nr} physical repeated-third triple primitive checks: J³φ(1)=1/12600, nonzero head multiplier.")

def hull(x,a,b,c):
    return x*(x-a)*(x-b)*(x-c)

ni=0
for a,b in ((Q(1,3),Q(4,9)),(Q(-3,8),Q(5,7)),(Q(5,12),Q(13,16))):
    c=-a*b*(a+b)/(a*a+b*b-4*a*b);a,b=a/c,b/c;c=Q(1)
    S=a+b;P=a*b
    assert len({Q(0),a,b,c})==4 and 2*S!=3 and S
    phi=lambda x:x**4/4-S*x**3/3+P*x*x/2
    psi=lambda x:x**5/20-S*x**4/12+P*x**3/6
    ell=lambda x:(-S+(4*S-3)*x)/(5*(2*S-3))
    ep=ell(Q(0))/2
    for t,A,bx,by,fx,fy in product((Q(7,5),Q(-5,3)),(Q(3,7),Q(-1,5)),
           (Q(-8,17),Q(5,8)),(Q(9,5),Q(-3,11)),(Q(2,5),Q(-7,11)),(Q(0),Q(8,9))):
        pp=hull(t,a,b,c)
        assert pp and t!=0 and fx!=fy
        assert psi(t)-ell(t)*phi(t)==ep*t*pp!=0
        bp=t-c-ell(t)
        jp=(t-c)*phi(t)-psi(t)
        F=phi(t)+A*pp
        g1,g2=bx*(fx-F),by*(fy-F)
        lp1,lp2=bx*(jp-fx*bp),by*(jp-fy*bp)
        lh1,lh2=bx*(-psi(t)+fx*ell(t)),by*(-psi(t)+fy*ell(t))
        if direct:
            ident=lp2*g1-g2*lp1
        else:
            ident=bx*by*(fx-fy)*(jp-bp*F)
        assert ident==lp2*g1-g2*lp1==bx*by*(fx-fy)*(jp-bp*F)
        ratio=by*fy/(bx*fx)
        assert lp2-ratio*lp1==by*(1-fy/fx)*jp
        assert lh2-ratio*lh1==-by*(1-fy/fx)*psi(t)
        assert lp2-ratio*lp1 or lh2-ratio*lh1
        ni+=1
print(f"{ni} undivided separated-amplitude two-row controls, including zero second f.")

def dot(a,b):
    return sum((u*v for u,v in zip(a,b)),Q(0))
def mv(M,v):
    return [dot(row,v) for row in M]
def mm(M,N):
    return [[dot(row,col) for col in zip(*N)] for row in M]
def sub(M,N):
    return [[x-y for x,y in zip(a,b)] for a,b in zip(M,N)]

nt=0
for s,a,b,c in ((Q(6,7),Q(1,6),Q(5,8),Q(1)),(Q(-1,5),Q(1,3),Q(-3,4),Q(1))):
    for ds,d,Gx,Gy,xy in product((Q(2,13),Q(-4,5)),(Q(0),Q(5,11)),
                                  (Q(4,9),Q(-5,17)),(Q(1,13),Q(-8,5)),(Q(0),Q(6,11))):
        x=s+ds;y=x
        ts=[Q(0),a,b,c,s,x,y]
        P=[Q(0)]*4+[Q(-7,13),Q(6,13),Q(-5,17)]
        H=[Q(0)]*4+[Q(2,9),Q(4,9),Q(-5,3)]
        G=[Q(0)]*5+[Gx,Gy]
        L=[[Q(0) for _ in ts] for _ in ts]
        for i in range(1,7):
            for j in range(i):L[i][j]=Q(3*i-j,19)
        L[4][4]=ds; L[5][5]=Q(0);L[6][6]=d;L[6][5]=xy
        Lp=mv(L,P);Lg=mv(L,G)
        if direct:
            Y=[[t if i==j else Q(0) for j in range(7)] for i,t in enumerate(ts)]
            L2=mm(L,L);L3=mm(L,L2)
            C=sub(mm(Y,L),mm(L,Y))
            Kp=mv(sub(C,L2),P)
            CLg=mv(C,Lg);L3g=mv(L3,G)
        else:
            Kp=[sum(((ts[i]-ts[j])*L[i][j]*P[j] for j in range(i)),Q(0))-mv(L,Lp)[i] for i in range(7)]
            CLg=[sum(((ts[i]-ts[j])*L[i][j]*Lg[j] for j in range(i)),Q(0)) for i in range(7)]
            L3g=mv(L,mv(L,Lg))
        assert Lp[5]==L[5][4]*P[4]!=0 and Lg[:6]==[0]*6
        assert Kp[6]==-xy*Lp[5]-d*Lp[6]
        assert CLg[6]==0 and L3g[6]==d*d*Lg[6] and Lg[6]==xy*Gx+d*Gy
        # If both earlier active taps and the new diagonal vanish, the true
        # triple advance at an initial-label repeat remains zero.
        L[6][4]=L[6][5]=L[6][6]=Q(0)
        assert mv(L,H)[6]==mv(L,mv(L,mv(L,H)))[6]==0
        nt+=1
print(f"{nt} exact literal commutators on separated physical rows at the same extra inverse clock.")

ns=0
for gap,w1,w2 in product((Q(0),Q(-5,7),Q(8,17)),(Q(0),Q(-4,9)),(Q(7,3),Q(-1,5))):
    assert w1!=w2
    a,b=gap,-gap
    if direct:
        assert ((a+b==0 and w1*a+w2*b==0)==(a==b==0))
    else:
        assert (a*w1+b*w2)==(w1-w2)*gap
    ns+=1
print(f"{ns} signed single-repeat splits (proper distinct amplitudes or literal terminal zero).")
