#!/usr/bin/env python3
"""D/S (1,1), front true star, the other D visible in rear, J unknown."""
from star_core import *
from itertools import combinations

def setup_other(lr):
    v=b-d
    if lr=='A2':y,rd,gy,gr=2*d-h,kap(v)/2,q(v)/2,(3*v-2,D0(v))
    elif lr=='A3':y,rd,gy,gr=(h+d)/2,q(v/2)/2,kap(v/2)/2,(3*v/2-2,D0(v/2))
    else:y,rd,gy,gr=2*h-d-2,kap(v)/2,kap(v)/2,(v-1,v-2)
    N0,N1=co(M,0),co(M,1);Mb=at(M,b);La=2*at(N,b)
    A0,A1=La*FH,-Mb*T
    Ma=La*M
    D00=f*A0+D*Ma;D01=f*A1
    G=La*gy*at(M,y)-at(N,y)*Mb
    def read(z,r):return at(A0,z)-L4(z)*Mb/r,at(A1,z)+La*chi*r
    def tr(D3,A):
        return ((10-5*m/3)*co(D3,3)+(10-10*m/9)*co(D3,1)/m**2
          -35*((6-m)*co(A,0)+m*m*(6-5*m/3)*co(A,2))/(12*m**4))
    pairs=(read(b,O/2),read(y,gy),read(d,rd),(tr(D00,A0),tr(D01,A1)))
    gu=(h,m,L4(a),L4(d),d-a,d-b,d-y,y-a,y-b,rd,gy,*gr,U,U-1,chi,at(P,d),at(P,b),at(P,y),
       N0*N0-co(P,1)*N0*N1+co(P,0)*N1*N1,La,at(N,y),Mb)
    guards=tuple(fl(g.numer) for g in gu);assert all(guards)
    vals=(G,*(z for rr in pairs for z in rr))
    for E in vals:assert strip(fl(E.denom),guards).is_constant()
    if G:GG=strip(fl(G.numer),guards)
    else:GG=C.constant(0)
    req=[]
    for j,k in combinations(range(len(pairs)),2):
        A0,A1=pairs[j];B0,B1=pairs[k];rr=A0*B1-A1*B0
        assert rr
        req.append((j,k,strip(fl(rr.numer),guards)))
    assert GG and deg(GG)[2]<=1
    return GG,req,guards,pairs

if __name__=='__main__':
    import sys
    for lr in sys.argv[1:] or ('A2','A3','S'):
        G,req,gu,_=setup_other(lr)
        gd=[p for p in gu if deg(p)[2]==0];gh=[p for p in gd if deg(p)[1]==0]
        print('D/S (1,1) visible-other star',lr,'G',deg(G),'J affine minors',[(i,j,deg(r)) for i,j,r in req],flush=True)
        bound=[]
        for i,j,r in req:
            U=G.resultant(r,'U')
            if U:
                U=strip(U,gd);bound.append(U)
                print('star product elimination',i,j,deg(U),[(deg(f),k) for f,k in U.factor()[1]],flush=True)
        ff=None
        for A,B in sorted(combinations(bound,2),key=lambda ij:sum(deg(p)[1] for p in ij)):
            R=A.resultant(B,'d')
            if not R:continue
            R=hp(strip(R,gh));ff=R if ff is None else ff.gcd(R)
            print('h exact projection',R.degree(),ff.degree(),flush=True)
            if ff.degree()<80:break
        if ff is not None:print('candidate exact h degrees',[(f.degree(),e) for f,e in ff.factor()[1]],flush=True)
