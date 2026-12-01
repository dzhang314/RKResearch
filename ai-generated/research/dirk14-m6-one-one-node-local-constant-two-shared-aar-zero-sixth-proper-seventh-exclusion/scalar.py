#!/usr/bin/env python3
"""True pure-zero sixth and proper seventh using two independent scalar determinants."""
from itertools import permutations
from math import isqrt
from sys import argv
from flint import nmod_poly
assert len(argv)==2 and argv[1] in ("fast","direct")
direct=argv[1]=="direct"
D=[1,-27,225,-825,1485,-1287,429]
for p in (202751,202987):
    assert p>13 and 429%p and all(p%i for i in range(2,isqrt(p)+1))
    P=lambda a=():nmod_poly(list(a),p)
    S,O,Z=P([0,1]),P([1]),P()
    dpoly=P(D)
    grid=[a for a in range(p) if int(dpoly(a))==0]
    assert len(grid)==6 and 0 not in grid and 1 not in grid and {(1-a)%p for a in grid}==set(grid)
    fixed=P([429])
    for a in grid:fixed*=S-a
    assert fixed==dpoly
    inv=lambda t:pow(int(t)%p,-1,p)
    def I(f):return P([0]+[int(t)*inv(i+1) for i,t in enumerate(f.coeffs())])
    def AT(f,t): return int(f(t))%p
    der=dpoly.derivative()
    C={}
    for t in grid:
        q,rem=divmod(dpoly,S-t)
        assert rem.is_zero() and AT(der,t)
        C[t]=t*(t-1)*inv(AT(I(S*(S-1)*q),1))%p
        assert C[t]
    def cf(f):return [P([int(f[i])]) for i in range(f.degree()+1)]
    def plus(f,g):return [(f[i] if i<len(f) else Z)+(g[i] if i<len(g) else Z) for i in range(max(len(f),len(g)))]
    def scale(f,b):return [b*a for a in f]
    def cross(f,g):
        y=[Z]*(len(f)+len(g)-1)
        for i,a in enumerate(f):
            for j,b in enumerate(g):y[i+j]=y[i+j]+a*b
        return y
    def val(f,t):
        y=Z
        for a in reversed(f):y=y*t+a
        return y
    def IP(f):return [Z]+[b*inv(i+1) for i,b in enumerate(f)]
    def prem(f,Q,m):
        f=f+[Z]*max(0,m+1-len(f))
        for i in reversed(range(2,m+1)):
            lc=f[i]
            f=scale(f[:i],Q[2])
            f[i-2]-=lc*Q[0];f[i-1]-=lc*Q[1]
        return f[:2]
    def pdiv_xroot(f,z):
        b=[Z]*(len(f)-1)
        for i in reversed(range(len(b))):b[i]=f[i+1]+(z*b[i+1] if i+1<len(b) else Z)
        assert f[0]+z*b[0]==Z
        return b
    def det(M):
        A=[list(row) for row in zip(*M)]
        n=len(A);ans=1
        for i in range(n):
            k=next((k for k in range(i,n) if A[k][i]%p),None)
            if k is None:return 0
            if i!=k:A[i],A[k]=A[k],A[i];ans=-ans
            a=A[i][i]
            ans=ans*a%p
            for j in range(i+1,n):
                v=A[j][i]*inv(a)%p
                for k in range(i+1,n):A[j][k]=(A[j][k]-v*A[i][k])%p
        return ans
    def res(f,g,m,n):
        A=[[int(f[i-j]) if 0<=i-j<=m else 0 for i in range(m+n)] for j in range(n)]
        A+=[[int(g[i-j]) if 0<=i-j<=n else 0 for i in range(m+n)] for j in range(m)]
        return det(A)
    def spec(f,j):return P([AT(a,j) for a in f])
    count=0
    for a,b in permutations(grid,2):
        z=-a*b*(a+b)*inv(a*a+b*b-4*a*b)%p
        assert z!=0 and z not in grid
        h3=(S-a)*(S-b)*(S-z);p4=S*h3;p3=S*(S-a)*(S-b);phi=I(p3)
        le=P([a*b*(a+b)*inv(5*(2*a-b)*(2*b-a))%p,-6*(a-b)**2*inv(5*(2*a-b)*(2*b-a))%p])
        assert all(AT(phi,t) for t in (a,b,z)) and AT(h3,0)
        assert all(AT(I(S*p3),t)==AT(phi,t)*AT(le,t)%p for t in (a,b,z))
        W=O
        missing=tuple(d for d in grid if d not in (a,b))
        for t in missing:W*=S-t
        assert AT(W,z)
        e0=(p4*I(phi)-phi*I(p4));e1=(-p4*(S-le)+I(p4)+phi*(le-z));e2=z-le
        for r in (a,b):
            rv=(1-r)%p
            dv,rem=divmod(dpoly,S-rv)
            assert rem.is_zero()
            iv=I(S*dv*inv(rv*AT(der,rv)))
            A={}
            Dd={}
            for d in missing:
                L=O
                for t in missing:
                    if t!=d:L*=(S-t)*inv(d-t)
                A[d]=cf(L)
                dJ=AT(iv,1-d)
                Dd[d]=C[d]*inv(dJ*d*(d-z))%p
            psi0=sum(A[d][3]*Dd[d]*(d-S) for d in missing)
            psi1=sum(A[d][3]*Dd[d]*d*(d-S) for d in missing)
            assert psi0.degree()<=1 and psi1.degree()<=1
            assert (int(psi0[0])*int(psi1[1])-int(psi0[1])*int(psi1[0]))%p
            B2=[Z,Z,Z,Z]
            for d in missing:
                B2=plus(B2,scale(A[d],Dd[d]*(d-S)*(psi1-d*psi0)))
            assert B2[3].is_zero()
            B2=B2[:3]
            assert B2[2].degree()==2
            assert all(val(B2,t)==Dd[t]*(t-S)*(psi1-t*psi0) for t in missing)
            U=scale(cf(W),AT(phi,z)*(z-S))
            V=scale([-S,O],AT(W,z))
            F4=plus(plus(cross(cf(e0),cross(V,V)),cross(cf(e1),cross(U,V))),cross(cf(e2),cross(U,U)))
            F4=pdiv_xroot(pdiv_xroot(F4,z),z)
            rF=prem(F4,B2,8)
            G4=B2[2]*rF[0]**2-B2[1]*rF[0]*rF[1]+B2[0]*rF[1]**2
            G4,re=divmod(G4,B2[2]**7)
            assert re.is_zero()
            J6=IP(cross(cf(p4),B2))
            C2=[Z,Z,Z]
            for d in (a,b,z):
                L=O
                for t in (a,b,z):
                    if t!=d:L*=(S-t)*inv(d-t)
                C2=plus(C2,scale(cf(L),val(J6,d)*inv(AT(phi,d))))
            Vq=plus(C2,scale(cf(h3),-C2[0]*inv(AT(h3,0))))
            Ez=plus(cross(U,Vq),scale(cross(J6,V),-1))
            M=cf(W*S*h3)
            rE=prem(Ez,B2,8);rM=prem(M,B2,8)
            Gz=rE[0]*rM[1]-rE[1]*rM[0]
            assert G4.degree()==20 and Gz.degree()==31
            R4,r4=divmod(G4,W);Rz,rz=divmod(Gz,W)
            assert r4.is_zero() and rz.is_zero() and R4.degree()==16 and Rz.degree()==27
            assert R4.gcd(Rz).degree()==0
            if direct:
                assert res(R4,Rz,16,27)
                for j in range(32):
                    B=spec(B2,j);F=spec(F4,j)
                    assert AT(G4,j)==res(B,F,2,8)
                    if B.degree()==2:
                        b2=pow(int(B[2]),7,p)
                        D1=(spec(Ez,j)%B)*b2;D2=(spec(M,j)%B)*b2
                        assert D1==spec(rE,j) and D2==spec(rM,j)
                        assert AT(Gz,j)==(int(D1[0])*int(D2[1])-int(D1[1])*int(D2[0]))%p
            count+=1
    assert count==60
    print(p,"60 exact true pole fibres, full (20,31) gates; exact missing-divisor removal leaves full (16,27) coprime")
