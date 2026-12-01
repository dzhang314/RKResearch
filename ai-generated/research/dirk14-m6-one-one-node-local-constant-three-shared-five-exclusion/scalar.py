#!/usr/bin/env python3
"""Complete finite root fibres of the own-fourth and opposite-three tests."""
from fractions import Fraction
from itertools import combinations, permutations
from math import comb, isqrt
from sys import argv
from flint import nmod_poly, nmod_mpoly_ctx, fq_default_poly_ctx, fmpz_mod_poly_ctx

assert len(argv)==2 and argv[1] in {"fast","direct"}
direct=argv[1]=="direct"
D=[1,-27,225,-825,1485,-1287,429]
def zadd(a,b):
    z=[(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b)))]
    while z and z[-1]==0:z.pop()
    return z
def zscale(a,x):return [x*t for t in a] if x else []
def zprod(*A):
    r=[1]
    for a in A:
        z=[0]*(len(a)+len(r)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(r):z[i+j]+=x*y
        r=z
    return r
def zpow(a,n):return zprod(*[a]*n)
x=[0,1];H=[1,-4,1];g=[0,-1,-1]
Lam=zadd(zscale(zpow(g,4),3),
         zadd(zscale(zprod([1,1],zpow(g,3),H),-4),zscale(zprod(x,zpow(g,2),zpow(H,2)),6)))
aa=[zadd(zprod([-1,2],zpow(x,j)),zprod([-2,1],zpow(x,3))) for j in range(4)]
bb=[zadd(zprod([-1,2],zpow(g,j),zpow(H,4-j)),zscale(Lam,-1)) for j in range(4)]
def jet(P,a,j):
    return sum(v*comb(i,j)*a**(i-j) for i,v in enumerate(P) if i>=j)
for j,(A,B) in enumerate(zip(aa,bb)):
    assert len(A)<=5 and len(B)<=10
    assert all(jet(P,0,m)==0 for P in (A,B) for m in range(j))
    assert jet(A,1,0)==0
    assert all(jet(B,1,k)==8*jet(A,1,k) for k in range(2))
    assert jet(B,2,0)==81*jet(A,2,0)
    assert all(jet(B,Fraction(1,2),k)==0 for k in range(2))
assert all(jet(aa[0],1,k)==0 for k in range(3))
assert all(jet(bb[0],1,k)==8*jet(aa[0],1,k) for k in range(4))
print("integer coefficient jets certify the universal forbidden factor and degree bound 39")

for p in (1237,202751,202987):
    assert p>43 and 429%p and all(p%i for i in range(2,isqrt(p)+1))
    M=fmpz_mod_poly_ctx(p)
    grid=[x for x in range(p) if int(nmod_poly(D,p)(x))==0]
    assert len(grid)==6 and 0 not in grid and 1 not in grid
    t=nmod_poly([0,1],p);dd=nmod_poly(D,p)
    all6=nmod_poly([429],p)
    for x in grid:all6*=t-x
    assert all6==dd
    C=nmod_mpoly_ctx.get(["r","u"],modulus=p);r,u=C.gens()
    ar=[sum(c*r**i for i,c in enumerate(P)) for P in aa]
    br=[sum(c*r**i for i,c in enumerate(P)) for P in bb]
    forb=t**9*(t-1)**11*(t-2)**3*(2*t-1)**6
    bad=t*(t-1)*(t+1)*(t-2)*(2*t-1)*(1+t*t-4*t)*(3*t*t-7*t+3)
    inv=lambda n:pow(n%p,-1,p)
    def uv(A):
        d=A.to_dict()
        assert all(j==0 for i,j in d)
        if not d:return nmod_poly([],p)
        a=[0]*(1+max(i for i,j in d))
        for (i,j),v in d.items():a[i]=int(v)
        return nmod_poly(a,p)
    def det(A,one,zero,inv_fn):
        A=[v[:] for v in A]
        q=one
        for i in range(len(A)):
            k=next((k for k in range(i,len(A)) if A[k][i]!=zero),None)
            if k is None:return zero
            if k!=i:
                A[i],A[k]=A[k],A[i]
                q=-q
            s=A[i][i]
            q*=s
            for j in range(i+1,len(A)):
                if A[j][i]!=zero:
                    d=A[j][i]*inv_fn(s)
                    for h in range(i+1,len(A)):
                        A[j][h]-=d*A[i][h]
                    A[j][i]=zero
        return q
    def det_mod(A):
        A=[[x%p for x in row] for row in A]
        q=1
        for i in range(len(A)):
            k=next((k for k in range(i,len(A)) if A[k][i]),None)
            if k is None:return 0
            if k!=i:
                A[i],A[k]=A[k],A[i]
                q=-q
            v=A[i][i];q=q*v%p
            for j in range(i+1,len(A)):
                c=A[j][i]*inv(v)%p
                for h in range(i+1,len(A)):
                    A[j][h]=(A[j][h]-c*A[i][h])%p
                A[j][i]=0
        return q%p
    def polynom(roots):
        h=nmod_poly([1],p)
        for x in roots:h*=t-x
        return h
    def fixvals(s,a):
        # monic cubic and fixed missing/anomalous order in this bank
        w=polynom(s)
        X=s+(a,)
        P=[sum(int(w[j])*pow(x,j+2,p)*inv(j+2) for j in range(4))%p for x in X]
        Q=[sum(int(w[j])*pow(x,j+3,p)*inv(j+3) for j in range(4))%p for x in X]
        assert all(P)
        A=B=0
        for i,x in enumerate(X):
            v=1
            for j,y in enumerate(X):
                if i!=j:v=v*(x-y)%p
            z=Q[i]*inv(v*P[i])%p
            A=(A+z)%p;B=(B+x*z)%p
        assert A!=0
        L=[(B-x*A)%p for x in s]
        assert all(L)
        return P[:-1],L
    def beta_Dprime(x):
        q,rem=divmod(dd,t-x);assert rem.is_zero()
        h=t*(t-1)*q
        ans=sum(int(h[i])*inv(i+1) for i in range(h.degree()+1))*inv(x*(x-1))%p
        assert ans!=0
        return ans
    bt={x:beta_Dprime(x) for x in grid}
    nu=0;nq=0;nc=0;nf=0
    for s in combinations(grid,3):
        w=polynom(s)
        G=sum(int(w[i])*ar[i]*u**i for i in range(4))
        F=sum(int(w[i])*br[i]*u**i for i in range(4))
        R=uv(G.resultant(F,"u"))
        assert R.degree()==39
        # Independent padded determinant, including singular leading specializations.
        for a in range(40):
            g0=[int(w[i])*sum(c*a**j for j,c in enumerate(A))%p for i,A in enumerate(aa)]
            f0=[int(w[i])*sum(c*a**j for j,c in enumerate(B))%p for i,B in enumerate(bb)]
            B6=[[0]*6 for _ in range(6)]
            for j in range(3):
                B6[j][j:j+4]=g0[::-1]
                B6[j+3][j:j+4]=f0[::-1]
            assert det_mod(B6)==int(R(a))
        Rs,rem=divmod(R,forb)
        assert Rs.degree()==10 and rem.is_zero() and Rs.gcd(bad).degree()==0
        fac,terms=Rs.factor()
        back=nmod_poly([int(fac)],p)
        for Xi,m in terms:back*=Xi**m
        assert back==Rs and sum(Xi.degree()*m for Xi,m in terms)==10
        charts=[]
        for a in grid:
            if a in s:continue
            p1,lf=fixvals(s,a)
            ratio=[v*inv(k)%p for v,k in zip(p1,lf)]
            op,lp=fixvals(tuple((1-x)%p for x in s),(1-a)%p)
            op_tail=[v*inv(q*bt[x])%p for v,q,x in zip(lp,op,s)]
            charts.append((ratio,op_tail))
        assert len(charts)==3
        for Xi,m in terms:
            modulus=M(list(map(int,Xi.coeffs())))
            assert modulus.is_monic() and modulus.is_irreducible()
            Q=fq_default_poly_ctx(modulus=modulus)
            r0=Q.base_field().gen()
            X,O,Z=Q([0,1]),Q([1]),Q([])
            one,zero=O[0],O[0]-O[0]
            assert Q(list(map(int,Xi.coeffs())))(r0)==zero
            sh=(1+r0*r0-4*r0);sg=-r0*(1+r0)
            assert sh!=zero and sg!=zero and (2*r0-1)!=zero and (2-r0)!=zero
            ar0=Q([int(w[i])*sum((v*r0**j for j,v in enumerate(A)),zero) for i,A in enumerate(aa)])
            br0=Q([int(w[i])*sum((v*r0**j for j,v in enumerate(B)),zero) for i,B in enumerate(bb)])
            assert ar0.degree()==3
            gd=ar0.gcd(br0)
            assert gd.degree()==1 and gd[1]!=zero
            a=-gd[0]/gd[1]
            b=r0*a
            z=sg*a/sh
            assert ar0(a)==zero and br0(a)==zero
            assert a!=zero and b!=zero and z!=zero and a!=b and a!=z and b!=z
            W=Q(list(map(int,w.coeffs())))
            assert all(W(v)!=zero for v in (a,b,z))
            H3=(X-a)*(X-b)*(X-z)
            p3=X*(X-a)*(X-b)
            p4=p3*(X-z)
            def J(U):return Q([0]+[v*inv(i+1) for i,v in enumerate(U)])
            ph=J(p3);U=J(X*p3);K=J(ph)
            pa,pb=ph(a),ph(b)
            assert pa!=zero and pb!=zero
            l1=(U(b)/pb-U(a)/pa)/(b-a)
            l0=U(a)/pa-a*l1
            assert l0-z!=zero
            ell=Q([l0,l1])
            assert J(p4)==(X-z)*ph-K
            rx=(pa/W(a))*W
            E=p4*(K-rx*(X-ell))+(rx-ph)*(J(p4)-rx*(ell-z))
            assert E.degree()==8
            count=Xi.degree()*m
            nu+=count
            hs=[H3(x) for x in s]
            assert all(h!=zero for h in hs)
            for cs,far in charts:
                B2=Z
                for i,x in enumerate(s):
                    v=O;den=1
                    for j,y in enumerate(s):
                        if i!=j:v*=X-y;den=den*(x-y)%p
                    B2+=v*(cs[i]*inv(den)/hs[i])
                assert B2.degree()==2
                assert all(B2(x)*hs[i]==one*cs[i] for i,x in enumerate(s))
                assert B2.gcd(E).degree()==0
                if direct:
                    sy=[[zero]*10 for _ in range(10)]
                    for j in range(8):sy[j][j:j+3]=[B2[i] for i in range(2,-1,-1)]
                    for j in range(2):sy[j+8][j:j+9]=[E[i] for i in range(8,-1,-1)]
                    assert det(sy,one,zero,lambda v: one/v)!=zero
                # Independent opposite-three gate from the same root census.
                far_mat=[[hs[i],x*hs[i],one*far[i]] for i,x in enumerate(s)]
                assert det(far_mat,one,zero,lambda v: one/v)!=zero
                nq+=count;nc+=count
        nf+=1
    assert (nf,nu,nq,nc)==(20,200,600,600)
    print(p,"20 missing sets; 200 complete first-three degrees; 600 own-fourth and 600 opposite-three exclusions")
