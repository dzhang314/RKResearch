#!/usr/bin/env python3
"""The rank-four fourth-stage determinant on two Gauss-eight split grids."""
from itertools import permutations
from math import comb, isqrt, prod
import sys


def verify(p,direct):
    assert p>13 and all(p%d for d in range(2,isqrt(p)+1))
    def inv(x):
        return pow(x%p,-1,p)
    def val(f,x):
        return sum(v*pow(x,j,p) for j,v in enumerate(f))%p
    def mul(f,g):
        h=[0]*(len(f)+len(g)-1)
        for i,a in enumerate(f):
            for j,b in enumerate(g):
                h[i+j]=(h[i+j]+a*b)%p
        return h
    def primitive(f,r):
        return sum(a*pow(r,k+1,p)*inv(k+1) for k,a in enumerate(f))%p
    def derivative(f):
        return [i*a%p for i,a in enumerate(f) if i]
    def hermite(nodes,r):
        out=[]
        for k in nodes:
            other=(0,)+tuple(s for s in nodes if s!=k)
            if direct:
                L=[1]
                for s in other:
                    b=inv(k-s)
                    L=mul(L,[-s*b,b])
                slope=val(derivative(L),k)
                fx=mul(mul(L,L),[1+2*k*slope,-2*slope])
                mx=mul(mul(L,L),[k,-1])
                out.append((val(derivative(fx),r),val(fx,r),
                            val(derivative(mx),r),val(mx,r)))
            else:
                l=prod((r-s)*inv(k-s) for s in other)%p
                A=sum(inv(k-s) for s in other)%p
                B=sum(inv(r-s) for s in other)%p
                c=1-2*(r-k)*A
                out.append((2*l*l*(B*c-A)%p,l*l*c%p,
                            -l*l*(1+2*(r-k)*B)%p,-l*l*(r-k)%p))
        return out

    leg=[(-1)**(8+j)*comb(8,j)*comb(8+j,j) for j in range(9)]
    roots=tuple(r for r in range(1,p) if val(leg,r)==0)
    assert len(roots)==8
    monic=[1]
    for r in roots:
        monic=mul(monic,[-r,1])
    assert monic==[a*inv(leg[-1])%p for a in leg]
    assert primitive(monic,1)==0
    v={}
    for r in roots:
        f=[1]
        for s in roots:
            if s!=r:
                f=mul(f,[-s,1])
        H=primitive(f,1)
        I=primitive([0]+f,1)
        assert H and I and I==r*H%p
        v[r]=inv(H)
        assert v[r]==r*inv(I)%p

    count=0
    aggregate=1
    for a,t,d,e in permutations(roots,4):
        P=(d*(d-a)*(d-t))**2%p
        B=2*P*(inv(d)+inv(d-a)+inv(d-t))%p
        assert B and P
        third=hermite((a,t),d)
        f,Jf,m,Jm=map(list,zip(*hermite((a,t,d),e)))
        vs=[v[r] for r in (a,t,d)]
        dot=lambda u,w:sum(a*b for a,b in zip(u,w))%p
        W,N=dot(vs,f),(dot(vs,Jf)-v[e])%p
        assert W
        U=[]
        if direct:
            de3=P*inv(B)%p
            de4=N*inv(W)%p
            ht=(1,0,third[0][1]-de3*third[0][0])
            hu=(0,1,third[1][1]-de3*third[1][0])
            for h in (ht,hu):
                Rh=[r*a for r,a in zip((a,t,d),h)]
                he=dot(h,Jf)-de4*dot(h,f)
                U.append(((de4*dot(Rh,f)-dot(Rh,Jf)+e*he)%p,
                          (de4*(dot(h,m)+he)-dot(h,Jm))%p))
            factor=1
        else:
            ha,ht=[B*j-P*f for f,j,_,_ in third]
            for h in ((B,0,ha),(0,B,ht)):
                Rh=[(r-e)*a for r,a in zip((a,t,d),h)]
                row1=N*dot(Rh,f)-W*dot(Rh,Jf)
                row2=N*(W*(dot(h,m)+dot(h,Jf))-N*dot(h,f))-W*W*dot(h,Jm)
                U.append((row1%p,row2%p))
            factor=inv(B*B*W**3)
        determinant=(U[0][0]*U[1][1]-U[1][0]*U[0][1])*factor%p
        assert determinant,(p,a,t,d,e)
        aggregate=aggregate*determinant%p
        count+=1
    assert count==1680
    print(f"{p}: 8 simple Gauss nodes and both v-normalizations; {count} fourth determinants; normalized product {aggregate}.")


if __name__=="__main__":
    assert sys.argv[1:] in ([],["direct"])
    for p in (2141,3371):
        verify(p,bool(sys.argv[1:]))
