"""Exact first11 offhost two-conform-model second-host8 exclusions (python-flint 0.9.0)."""
if not __debug__:
    raise RuntimeError("Run without Python optimization.")
import argparse
import math
from itertools import combinations
from functools import reduce
from flint import nmod_poly, fq_default_ctx, fq_default_poly_ctx

def run(p, verbose=False, stop_first=False):
    inv=lambda x:pow(int(x)%p,-1,p)
    P0=lambda a:nmod_poly([int(x)%p for x in a],p)
    X=P0([0,1])
    prod=lambda xs:reduce(lambda x,y:x*y,xs,P0([1]))
    def hull(xs):return prod(X-x for x in xs)
    def integ(f,j=0):return sum(int(x)*inv(i+j+1) for i,x in enumerate(f))%p
    R=[int(x) for x,_ in P0([-1,20,-120,300,-330,132]).roots()]
    if len(R)!=5 or 0 in R or 1 in R:
        return None
    R=sorted(R)
    full=[0,1]+R
    def omega(x):
        f=hull(y for y in full if y!=x)
        return integ(f)*inv(f(x))%p
    # exact fixed data
    def fixed(a,k):
        K=k*inv(a)%p
        Y=[t*inv(a)%p for t in R if t not in (a,k)]
        P=hull(Y)
        I=[integ(P,j) for j in range(3)]
        b0=(I[0]-I[1]*inv(K))*inv(P[0])%p
        b1=(I[2]*inv(K)-I[1])*inv(P[0])%p
        RR=[(1-t)%p for t in R if t not in (a,k)]
        h=(1-k)%p
        PR=hull(RR)
        PH=int(PR(h))
        Lam=(h*int(PR.derivative()(h))*inv(PH)+2)%p
        FH=-omega(k)*pow(h,3,p)*PH*inv(Lam)%p
        cs=[omega((1-r)%p)*r*r*(r-h)**2*int(PR.derivative()(r))%p for r in RR]
        s1=sum(RR);s2=sum(r*t for r,t in combinations(RR,2))
        Z2=P0([h**3*(h*h-h*s1+s2)-h*h*PH,h**3*(h-s1)+9*h*PH,h**3-6*PH])
        assert Z2.degree()==2 and Z2.gcd(Z2.derivative()).degree()==0
        ell=[]
        for y in Y:
            q=hull(t for t in Y if t!=y)
            ell.append(q*inv(q(y)))
        return K,Y,P,I,b0,b1,RR,h,FH,cs,Z2,ell

    F=fq_default_ctx(p,2,'j',fq_type='FQ_NMOD')
    Q=fq_default_poly_ctx(F)
    v=Q.gen()
    def pmul(a,b):
        c=[Q(0) for _ in range(len(a)+len(b)-1)]
        for i,u in enumerate(a):
            for j,w in enumerate(b):c[i+j]+=u*w
        return c
    def pe(a,x):return sum((u*x**i for i,u in enumerate(a)),Q(0))
    def integq(a):return sum((u*inv(i+1) for i,u in enumerate(a)),Q(0))
    def resultant(f,g,m,n):
        A=[[F(0) for _ in range(m+n)] for _ in range(m+n)]
        for j in range(n):
            for i in range(m+1):A[i+j][j]=f[i]
        for j in range(m):
            for i in range(n+1):A[i+j][n+j]=g[i]
        d=F(1)
        for i in range(m+n):
            k=next((j for j in range(i,m+n) if A[j][i]!=0),None)
            if k is None:return F(0)
            if k!=i:A[k],A[i]=A[i],A[k];d=-d
            u=A[i][i];d*=u
            for j in range(i+1,m+n):
                v=A[j][i]/u
                for l in range(i,m+n):A[j][l]-=v*A[i][l]
        return d

    results=[]
    for a in R:
        for k in R:
            if a==k:continue
            K,Y,P,I,b0,b1,RR,h,FH,cs,Z2,ell=fixed(a,k)
            s=K; T=2*s%p;PK=int(P(K));PT=int(P(T))
            S=(s*int(P.derivative()(T))+PT)%p
            Pq=Q([int(c) for c in P])
            qv=Pq+v*v*(T-v)
            Dbar=[-int(P[0])*v*(T-v),(v-T)*(int(P[1])*v+int(P[0])),qv]
            M3=pmul(Dbar,[Q(-T),Q(1)])
            DJ=3*v*v*PT*PT*(T-v)
            Lbar=-pe(Dbar,s)*(PT*(v-s)-S*(T-v))-2*inv(3)*DJ
            Wbar=3*s**3*PT**2*Pq
            ZK=(T*I[1]-I[2])*inv(K)*inv(T-K)%p
            ZT=(I[2]-K*I[1])*inv(T)*inv(T-K)%p
            B1=(b0+b1*inv(T))%p
            for Z,m in Q([int(c) for c in Z2]).roots():
                ai=[-cs[i]*Y[i]**2*(Y[i]-T)**2*(RR[i]-Z) for i in range(3)]
                AZ=math.prod(ai,start=F(1))
                U=[sum((math.prod((ai[j] for j in range(3) if j!=i),start=F(1))*(v-Y[i])*int(ell[i][d])
                        for i in range(3)),Q(0)) for d in range(3)]
                ph=FH*(h-Z)
                H= (PK*Lbar+2*inv(3)*Wbar)*AZ-3*s**3*PT**2*ph*2*inv(3)*pe(M3,K)*pe(U,K)
                HK=pmul(M3,U); MI=integq(HK)-B1*HK[0]
                E=2*inv(3)*ph*MI-2*inv(3)*(ph*pe(M3,K)*pe(U,K)-Pq*AZ)*ZK*inv(PK)+4*inv(3)*inv(PT)*Pq*AZ*ZT
                # fixed-cap resultant, genuine degree drops need guarded check
                res=resultant(H,E,3,3)
                gg=H.gcd(E)
                results.append((a,k,H.degree(),E.degree(),gg.degree(),int(res.norm()),
                                int(H[3].norm()),int(E[3].norm())))
    assert len(results)==40 and all(r[2:5]==(3,3,0) and r[5]!=0 for r in results)
    pr=[math.prod(r[i] for r in results)%p for i in (5,6,7)]
    assert pr==[224,784,548]
    print('host3 then8: all40 tail residues; cubics coprime, resultant/leader norm products224,784,548',flush=True)
    def interp(vals):
        a=P0([0]);b=P0([1])
        for j,v in enumerate(vals):
            a+=b*((v-int(a(j)))*inv(b(j))%p)
            b*=X-j
        return a
    def make(f,s,Z):
        K,Y,P,I,b0,b1,RR,h,FH,cs,Z2,ell=f
        T=2*s%p; PS=int(P(s));PT=int(P(T));PK=int(P(K))
        r=Q.gen()
        M3=pmul([Q(-s),Q(1)],pmul([-r,Q(1)],[Q(-T),Q(1)]))
        D=[cs[i]*(RR[i]-Z)*pe(M3,Y[i]) for i in range(3)]
        JP=math.prod(D,start=Q(1))
        U=[sum((math.prod((D[j] for j in range(3) if j!=i),start=Q(1))*int(ell[i][d])
                        for i in range(3)),Q(0)) for d in range(3)]
        ph=FH*(h-Z);MK=pe(M3,K);UK=pe(U,K)
        DJ=3*(T-r)**2*PT
        L0=-(T-r)*PT;L1=(5*s-2*r)*PT-4*(T-r)*PS
        Jbar=pmul(pmul([Q(-1),Q(1)],[-r,Q(s)]),[L0-2*L1,L1])
        q2=Jbar[3];q1=Jbar[2]+2*q2;q0=Jbar[1]+2*q1
        assert Jbar[0]+DJ*inv(3)+2*q0==0
        QB=[q0+7*inv(3)*DJ,q1-2*DJ,q2]
        L2=sum((u*K**i*s**(2-i) for i,u in enumerate(QB)),Q(0))+DJ*(K*K*inv(4)+5*K*s*inv(4)-13*s*s*inv(6))
        delta=(K**5*inv(4)-5*K**4*s*inv(4)+5*K**3*s*s*inv(3))%p
        H=(PK*s**3*L2+PS*delta*DJ)*JP-delta*PS*DJ*ph*MK*UK
        HU=pmul(M3,U)
        # M3(0)=-s*r*T; subtract B1=(b0+b1/T) exactly
        MI=integq(HU)+s*r*(b0*T+b1)*U[0]
        E=6*PT*delta*(ph*MI*K*PK*(T-K)-(ph*MK*UK-JP)*(T*I[1]-I[2]))+4*K*PK*s**4*JP*(I[2]-K*I[1])
        g=Q([-s*s*int(P[0]),-s*(s*int(P[1])+int(P[0])),s**3+PS])
        return resultant(g,H,2,5),resultant(g,E,2,3)
    rows=[]
    for a in R:
        for k in R:
            if a==k:continue
            f=fixed(a,k);K,Y,P,I,b0,b1,RR,h,FH,cs,Z2,ell=f
            zz=Q([int(c) for c in Z2]).roots()
            Hvals=[];Evals=[]
            for s in range(95):
                r0=make(f,s,zz[0][0]);r1=make(f,s,zz[1][0])
                Hvals.append(int(r0[0]*r1[0]))
                if s<=66:Evals.append(int(r0[1]*r1[1]))
            H=interp(Hvals);E=interp(Evals)
            PT=P0([int(c)*2**j for j,c in enumerate(P)])
            assert P.gcd(PT).degree()==0 and P(K) and P(K*inv(2)%p)
            fac=P**8*PT**6*(K-2*X)**4
            S,rr=divmod(E,fac)
            assert rr.is_zero() and S.degree()==20 and S.gcd(H).degree()==0
            rows.append((a,k,H.degree(),E.degree(),S.degree(),int(H[94]),int(E[66]),int(S[20])))
    assert len(rows)==20 and all(r[2:5]==(94,66,20) for r in rows)
    pr=[math.prod(r[i] for r in rows)%p for i in (5,6,7)]
    assert pr==[133,402,687]
    print('host6/7 then8: all20 fixed pairs; norm degrees94,66,20; all saturated gcds1; leaders133,402,687',flush=True)
if __name__=='__main__':run(797)
