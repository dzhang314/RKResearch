#!/usr/bin/env python3
"""Fixed four-head cubic and two independent true strict-prefix fits."""
from itertools import permutations
from math import comb,isqrt
from algebra import (Prime,Monic,lin,conv,integer_J,det_int,det_mod,div_z,
                     ev,pm,ps,pa,rs,coeff)
D=[1,-27,225,-825,1485,-1287,429]
G=[0]+D
DEN=840
EXPECTED={1237:1216,1361:472,202751:64150,202987:38764}
leg7=[(-1)**(7+k)*comb(7,k)*comb(7+k,k) for k in range(8)]
assert [56*v for v in D]==[j*leg7[j] for j in range(1,8)]
assert D==[sum(D[j]*comb(j,k)*(-1)**k for j in range(k,7)) for k in range(7)]
for p,expected in EXPECTED.items():
    assert DEN%p and 429%p and all(p%i for i in range(2,isqrt(p)+1))
    f=Prime(p)
    roots=[x for x in range(p) if not lin(D,x)%p]
    assert len(roots)==6 and 0 not in roots and 1 not in roots
    product=1;count=0
    def integ(a):
        return [0]+[c*pow(i+1,-1,p)%p for i,c in enumerate(a)]
    def jt(a,z):
        v=ev(f,integ(a),z)
        assert v==integer_J(a,z)*pow(DEN,-1,p)%p
        return v
    def cut(a,z):
        q,r=div_z(a,z);assert r%p==0
        return [x%p for x in q]
    for theta,A in permutations(roots,2):
        om=[u for u in roots if u not in (theta,A)]
        P0=cut(cut(D,theta),A)
        pb=ps(f,P0,pow(429,-1,p))
        assert all(ev(f,pb,j) for j in (theta,A,0))
        U=[]
        for u in om:
            a=cut(G,u);b=cut(pb,u)
            der=lin(b,u)%p
            ell=jt(a,A)*pow(lin(a,u)%p,-1,p)%p
            assert der and ell
            U=pa(f,U,ps(f,b,pow(ell*der*der%p,-1,p)))
        Uat=ev(f,U,theta)
        assert Uat
        K4=pa(f,pb,ps(f,U,-ev(f,pb,theta)*pow(Uat,-1,p)%p))
        assert len(K4)==5 and K4[-1]==1
        R3=cut(K4,theta)
        assert len(R3)==4 and R3[-1]==1 and ev(f,R3,A)!=0
        E=Monic(f,R3)
        assert E.norm(E.x)
        P0q=ev(E,list(map(E.cn,P0)),E.x)
        assert E.norm(P0q)
        m=pm(f,[0,1],[-theta%p,1]);mat=[]
        for q in (R3,E.mul(P0q,E.inv(E.x))):
            src=pm(f,m,q)
            J=integ(src)
            fit=E.mul(ev(E,list(map(E.cn,J)),E.x),E.inv(P0q))
            mat.append([jt(src,theta),ev(f,fit,theta)])
        v=det_mod(mat,p)
        assert v==det_int(mat)%p and v,(p,theta,A)
        count+=1;product=product*v%p
    assert count==30 and product==expected
    print(f"{p}: all {count} ordered pairs, nonzero two-fit determinant product {product}.")
print("Independent integer Bareiss, modular determinant and actual cubic unit checks passed.")
