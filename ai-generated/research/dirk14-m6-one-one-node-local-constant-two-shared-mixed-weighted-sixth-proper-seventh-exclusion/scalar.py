#!/usr/bin/env python3
"""Mixed ARA/RAA true quartic fit on both algebraic a branches, with active pole and exact factors."""
from itertools import permutations
from math import isqrt
from sys import argv
from flint import nmod_poly, fq_default_poly_ctx, fmpz_mod_poly_ctx

assert len(argv)==2 and argv[1] in ("fast","direct")
direct=argv[1]=="direct"
D=(1,-27,225,-825,1485,-1287,429)
for p in (202751,202987):
    assert p>13 and 429%p and all(p%i for i in range(2,isqrt(p)+1))
    K=fq_default_poly_ctx(p,2)
    fm=fmpz_mod_poly_ctx(p)(list(map(int,K.base_field().modulus().coeffs())))
    assert fm.degree()==2 and fm.is_monic() and fm.is_irreducible()
    P=lambda a=():K(list(a))
    S,O,Z=P([0,1]),P([1]),P()
    one,zero=O[0],Z[0]
    dpoly=P(D)
    nd=nmod_poly(list(D),p)
    grid=[a for a in range(p) if int(nd(a))==0]
    assert len(grid)==6 and 0 not in grid and 1 not in grid and {(1-a)%p for a in grid}==set(grid)
    rec=P([429])
    for a in grid:rec*=S-a
    assert rec==dpoly and dpoly.compose(1-S)==dpoly
    inv=lambda t:one/t
    def I(f):return P([0]+[t*inv(i+1) for i,t in enumerate(f)])
    def AT(f,t): return f(one*t)
    der=dpoly.derivative()
    C={}
    for t in grid:
        q,rem=divmod(dpoly,S-t)
        assert rem.is_zero() and AT(der,t)!=zero
        C[t]=t*(t-1)*inv(AT(I(S*(S-1)*q),1))
        assert C[t]!=zero
    def cf(f):return [P([f[i]]) for i in range(f.degree()+1)]
    def plus(f,g):return [(f[i] if i<len(f) else Z)+(g[i] if i<len(g) else Z) for i in range(max(len(f),len(g)))]
    def scale(f,b):return [b*a for a in f]
    def mul(f,g):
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
        d=len(Q)-1
        assert len(f)<=m+1
        f=f+[Z]*max(0,m+1-len(f))
        for i in reversed(range(d,m+1)):
            lc=f[i]
            f=scale(f[:i],Q[d])
            for k in range(d): f[i-d+k]-=lc*Q[k]
        return f[:d]
    def pdiv_xroot(f,z):
        b=[Z]*(len(f)-1)
        for i in reversed(range(len(b))):b[i]=f[i+1]+(z*b[i+1] if i+1<len(b) else Z)
        assert f[0]+z*b[0]==Z
        return b
    def spec(f,j):return P([AT(a,j) for a in f])
    def det(M):
        A=[list(row) for row in zip(*M)]
        n=len(A);ans=one
        for i in range(n):
            k=next((k for k in range(i,n) if A[k][i]!=zero),None)
            if k is None:return zero
            if i!=k:A[i],A[k]=A[k],A[i];ans=-ans
            a=A[i][i];ans=ans*a
            for j in range(i+1,n):
                v=A[j][i]*inv(a)
                for k in range(i+1,n):A[j][k]=A[j][k]-v*A[i][k]
        return ans
    def res(f,g,m,n):
        M=[[f[i-j] if 0<=i-j<=m else zero for i in range(m+n)] for j in range(n)]
        M+=[[g[i-j] if 0<=i-j<=n else zero for i in range(m+n)] for j in range(m)]
        return det(M)
    def interpol(ys):
        A,B=Z,O;ys=list(ys)
        for j in range(len(ys)):
            A+=B*ys[0]
            ys=[z-y for y,z in zip(ys,ys[1:])]
            B*= (S-j)*inv(j+1)
        return A
    def det3(c):
        (a,b,c0),(d,e,f),(g,h,i)=c
        return a*(e*i-f*h)-b*(d*i-f*g)+c0*(d*h-e*g)
    counts={'off':0,'active':0}
    for rb,rz in permutations(grid,2):
        b,z=one*rb,one*rz
        q=(b+z)*S*S+(b*b-4*b*z)*S+z*b*b
        assert q.degree()==2 and q[2]!=zero
        roots=q.roots()
        assert sum(m for a,m in roots)==2
        check=P([q[2]])
        for a,ma in roots:
            assert q(a)==zero
            check*=(S-a)**ma
        assert check==q
        for a,ma in roots:
            assert a!=zero and all(a!=one*k for k in grid)
            h3=(S-a)*(S-b)*(S-z);p4=S*h3;p3=S*(S-a)*(S-b);phi=I(p3)
            le=P([a*b*(a+b)*inv(5*(2*a-b)*(2*b-a)),-6*(a-b)**2*inv(5*(2*a-b)*(2*b-a))])
            assert all(AT(phi,t)!=zero for t in (a,b,z)) and AT(h3,0)!=zero
            assert all(AT(I(S*p3),t)==AT(phi,t)*AT(le,t) for t in (a,b,z))
            W=O
            missing=tuple(d for d in grid if d not in (rb,rz))
            for t in missing:W*=S-t
            assert AT(W,a)!=zero
            e0=(p4*I(phi)-phi*I(p4));e1=(-p4*(S-le)+I(p4)+phi*(le-z));e2=z-le
            for r,s in [(rb,rz),(rz,rb)]:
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
                    Dd[d]=C[d]*inv(dJ*(d-a))
                Bu=[Z]*4
                Bv=[Z]*4
                for d in missing:
                    bu=scale(A[d],Dd[d]*(d-S))
                    Bu=plus(Bu,bu);Bv=plus(Bv,scale(bu,d))
                kw=AT(phi,a)*inv(AT(W,a))*(a-S)
                def j1(B):
                    return val(IP(mul(B,cf(S*(S-r)))),r)
                j1W=j1(cf(W))
                H=[]
                for i,T in enumerate((Bu,Bv)):
                    B=mul(T,cf(S-a))
                    Hi=AT(phi,s)*j1(B)+kw*s**(i+1)*(C[r]*AT(der,r)*inv(429))
                    # The exact Lagrange fixed identity computed directly at residues.
                    lp=kw*val(B,s)*j1W+(AT(phi,s)*(s-S)-kw*AT(W,s))*j1(B)
                    assert lp==(s-S)*Hi
                    H.append(Hi)
                assert H[0].degree()<=1 and H[1].degree()<=1
                assert H[0][0]*H[1][1]-H[0][1]*H[1][0]!=zero
                for mode in ["off","active"]:
                    if mode=="off":
                        theta=S;k=kw
                        B3=plus(scale(Bu,H[1]),scale(Bv,-H[0]))
                        deg4=22
                    else:
                        theta=P([s]);k=P([AT(kw,s)])
                        B3=plus(scale([P([AT(q,s)]) for q in Bu],S),[P([AT(q,s)]) for q in Bv])
                        deg4=8
                    B=mul(B3,cf(S-a))
                    assert len(B3)==4
                    # Q=t(t-theta) (weighted six point);
                    # interpolation p = t[k W B(b)B(z)+B Aline].
                    d1=AT(phi,b)*(b-theta)-k*AT(W,b)
                    d2=AT(phi,z)*(z-theta)-k*AT(W,z)
                    da,db=val(B,b),val(B,z)
                    Aline=plus(scale(cf((S-z)*inv(b-z)),d1*db),scale(cf((S-b)*inv(z-b)),d2*da))
                    PR=mul(cf(S),plus(scale(cf(W),k*da*db),mul(B,Aline)))
                    J=IP(PR)
                    C2=[Z,Z,Z]
                    for d in (a,b,z):
                        L=O
                        for t in (a,b,z):
                            if t!=d:L*=(S-t)*inv(d-t)
                        C2=plus(C2,scale(cf(L),val(J,d)*inv(AT(phi,d))))
                    TF=plus(mul(scale(cf(W),k),C2),scale(mul([-theta,O],J),-1))
                    M=cf(W*h3)
                    r0=prem(TF,B3,8);r1=prem(M,B3,8);r2=prem([Z]+M,B3,8)
                    Gfit=det3((r0,r1,r2))
                    U=scale(cf(W),k)
                    V=[-theta,O]
                    F4=plus(plus(mul(cf(e0),mul(V,V)),mul(cf(e1),mul(U,V))),mul(cf(e2),mul(U,U)))
                    F4=pdiv_xroot(pdiv_xroot(F4,a),a)
                    G4=interpol([res(spec(B3,j),spec(F4,j),3,8) for j in range(deg4+1)])
                    if mode=='off':
                        assert G4.degree()==22 and Gfit.degree()==42
                        Ds=d1 if s==rb else d2
                        assert Ds.degree()==1
                        t0=-Ds[0]*inv(Ds[1])
                        assert t0!=a and t0!=s and AT(W,t0)!=zero and AT(Ds,t0)==zero
                        Bs=spec(B3,t0)
                        assert Bs.degree()==3 and AT(Bs,s)==zero and AT(Bs.derivative(),s)!=zero
                        assert all(divmod(g,Ds)[1].is_zero() for g in PR)
                        div=W*Ds**2
                        F,R=divmod(G4,div);Q,T=divmod(Gfit,div)
                        assert R.is_zero() and T.is_zero() and F.degree()==16 and Q.degree()==36
                        assert F.gcd(Q).degree()==0
                        if direct: assert res(F,Q,16,36)!=zero
                        fitdeg=42
                    else:
                        assert G4.degree()==8 and Gfit.degree()==20 and G4.gcd(Gfit).degree()==0
                        # The constant-L point is lambda=infinity. Its true E4 contact
                        # is already rejected by the highest homogeneous coefficient.
                        infinity=spec(Bu,s)
                        assert G4[8]==res(infinity,spec(F4,0),3,8)!=zero
                        if direct: assert res(G4,Gfit,8,20)!=zero
                        fitdeg=20

                    if direct:
                        for j in range(fitdeg+1):
                            Bj,Fj=spec(B3,j),spec(F4,j)
                            if Bj.degree()==3:
                                dr=(Fj % Bj)
                                rows=[[(dr*S**k % Bj)[i] for i in range(3)] for k in range(3)]
                                assert AT(G4,j)==Bj[3]**8*det(rows)
                                p6=Bj[3]**6
                                parts=[(spec(f,j)%Bj)*p6 for f in (TF,M,[Z]+M)]
                                assert all(f==spec(g,j) for f,g in zip(parts,(r0,r1,r2)))
                                # Our 3x3 determinant listed rows; transpose preserves its value.
                                mat=[[f[i] for i in range(3)] for f in parts]
                                assert AT(Gfit,j)==det(mat)
                            else:
                                assert AT(G4,j)==res(Bj,Fj,3,8)
                    counts[mode]+=ma
    assert counts=={'off':120,'active':120}
    print(p,"120 off-pole full (22,42) gates, exactly removed fixed (4+2) divisor, residual (16,36) coprime;"
          " 120 active-pole full (8,20) projective gates coprime")
