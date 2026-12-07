"""Exact complete remaining first11 offhost second-host9/10 exclusion (python-flint 0.9.0)."""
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


    from itertools import permutations
    def padd(a,b):
        c=[Q(0) for _ in range(max(len(a),len(b)))]
        for i,u in enumerate(a):c[i]+=u
        for i,u in enumerate(b):c[i]+=u
        return c
    def pscale(a,c):return [c*x for x in a]
    def pdiv(f,g):
        q=[Q(0) for _ in range(len(f)-len(g)+1)]
        r=list(f)
        for k in range(len(q)-1,-1,-1):
            qq,rr=divmod(r[k+len(g)-1],g[-1]);assert rr.is_zero()
            q[k]=qq
            for j,u in enumerate(g):r[k+j]-=qq*u
        assert all(u.is_zero() for u in r)
        return q
    def respoly(f,g,m,n):
        A=[[Q(0) for _ in range(m+n)] for _ in range(m+n)]
        for j in range(n):
            for i in range(m+1):A[i+j][j]=f[i]
        for j in range(m):
            for i in range(n+1):A[i+j][n+j]=g[i]
        return sum(((-1)**sum(perm[i]>perm[j] for i in range(m+n) for j in range(i+1,m+n))*
                    math.prod((A[i][perm[i]] for i in range(m+n)),start=Q(1))
                    for perm in permutations(range(m+n))),Q(0))
    rows=[]
    for a in R:
        for k in R:
            if a==k:continue
            K,Y,P,I,b0,b1,RR,h,FH,cs,Z2,ell=fixed(a,k)
            s=K;T=2*s%p;PK=int(P(K));PT=int(P(T))
            S=(s*int(P.derivative()(T))+PT)%p;Pq=Q([int(c) for c in P])
            qv=Pq+v*v*(T-v)
            Dbar=[-int(P[0])*v*(T-v),(v-T)*(int(P[1])*v+int(P[0])),qv]
            M3=pmul(Dbar,[Q(-T),Q(1)])
            DJ=3*v*v*PT*PT*(T-v)
            DH=[s**j*u for j,u in enumerate(Dbar)]
            L=[PT*v-2*S*(T-v),-s*PT+S*(T-v)]
            JB=pmul(DH,L)
            Qbar=padd([7*inv(3)*DJ,-2*DJ],pdiv(padd(JB,[inv(3)*DJ]),[Q(-2),Q(1)]))
            Q1=pe(Qbar,1)
            Wbar=3*s**3*PT**2*Pq
            Bbar=padd([(-26*inv(15))*DJ,DJ,inv(5)*DJ],pscale(Qbar,4*inv(5)))
            Fb=padd(pscale([Q(0),Q(0),Q(0),Q(4*inv(3)),Q(-1),Q(inv(5))],Wbar),
                    pmul([Q(int(c)*s**j) for j,c in enumerate(P)],Bbar))
            R8=pdiv(Fb,pmul(DH,[Q(-2),Q(1)]))
            assert all(u.degree()<=1 for u in R8)
            ZK=(T*I[1]-I[2])*inv(K)*inv(T-K)%p
            ZT=(I[2]-K*I[1])*inv(T)*inv(T-K)%p
            B1=(b0+b1*inv(T))%p
            for Z,m in Q([int(c) for c in Z2]).roots():
                ai=[-cs[i]*Y[i]**2*(Y[i]-T)**2*(RR[i]-Z) for i in range(3)]
                AZ=math.prod(ai,start=F(1))
                U=[sum((math.prod((ai[j] for j in range(3) if j!=i),start=F(1))*(v-Y[i])*int(ell[i][d])
                        for i in range(3)),Q(0)) for d in range(3)]
                ph=FH*(h-Z);Jc=Pq*AZ;Hc=ph*pe(M3,K)*pe(U,K)
                HH=pmul(M3,U);MI=integq(HH)-B1*HH[0]
                E=Q1*(PK*ph*MI+(Jc-Hc)*ZK)+4*inv(3)*inv(PT)*ZT*(Wbar*Hc+(PK*DJ-Wbar)*Jc)
                G=respoly([u*s**j for j,u in enumerate(U)],R8,2,2)
                G,rem=divmod(G,Pq)
                assert rem.is_zero()
                gg=E.gcd(G)
                rows.append((a,k,E.degree(),G.degree(),gg.degree(),str(gg),int(E[E.degree()].norm()),int(G[G.degree()].norm())))
    assert len(rows)==40 and all(r[2:5]==(6,1,0) for r in rows)
    pr=[math.prod(r[i] for r in rows)%p for i in (6,7)]
    assert pr==[781,601]
    print('host3 then9/10: all40 tail residues; pooled degree6, saturated stage degree1, all gcds1; leaders781,601',flush=True)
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
        ph=FH*(h-Z);MK=pe(M3,K);UK=pe(U,K);HC=ph*MK*UK
        DJ=3*(T-r)**2*PT
        L0=-(T-r)*PT;L1=(5*s-2*r)*PT-4*(T-r)*PS
        Jbar=pmul(pmul([Q(-1),Q(1)],[-r,Q(s)]),[L0-2*L1,L1])
        q2=Jbar[3];q1=Jbar[2]+2*q2;q0=Jbar[1]+2*q1
        assert Jbar[0]+DJ*inv(3)+2*q0==0
        QB=[q0+7*inv(3)*DJ,q1-2*DJ,q2]
        L2=sum((u*K**i*s**(2-i) for i,u in enumerate(QB)),Q(0))+DJ*(K*K*inv(4)+5*K*s*inv(4)-13*s*s*inv(6))
        delta=(K**5*inv(4)-5*K**4*s*inv(4)+5*K**3*s*s*inv(3))%p
        AN=K*K*(T-K)*L2+delta*DJ
        assert AN==-s*K*K*(K-s)*(K-r)*(s*L0+(K-T)*L1)
        HU=pmul(M3,U)
        MI=integq(HU)+s*r*(b0*T+b1)*U[0]
        E=AN*(K*(T-K)*PK*ph*MI+(JP-HC)*(T*I[1]-I[2]))+2*K*(I[2]-K*I[1])*(T-r)**2*(PS*s*K*K*(T-K)*(HC-JP)+s**4*PK*JP)
        Bbar=padd([(-26*inv(15))*DJ,DJ,inv(5)*DJ],pscale(QB,4*inv(5)))
        Fb=padd(pscale([Q(0),Q(0),Q(0),Q(4*inv(3)),Q(-1),Q(inv(5))],PS*DJ),
                    pmul([Q(int(c)*s**j) for j,c in enumerate(P)],Bbar))
        rem=pdiv(Fb,[Q(2),Q(-3),Q(1)])
        qu=[Q(0) for _ in range(3)]
        for j in (3,2,1):
            lead=rem[j]
            qu=[s*u for u in qu];qu[j-1]+=lead
            rem=[s*u for u in rem];rem[j]-=s*lead;rem[j-1]+=r*lead
        G=respoly(qu,[u*s**j for j,u in enumerate(U)],2,2)
        g=Q([-s*s*int(P[0]),-s*(s*int(P[1])+int(P[0])),s**3+PS])
        return resultant(g,G,2,12),resultant(g,E,2,5)
    rows=[]
    for a in R:
        for k in R:
            if a==k:continue
            f=fixed(a,k);K,Y,P,I,b0,b1,RR,h,FH,cs,Z2,ell=f
            zz=Q([int(c) for c in Z2]).roots()
            Gvals=[];Evals=[]
            for s in range(201):
                r0=make(f,s,zz[0][0]);r1=make(f,s,zz[1][0])
                Gvals.append(int(r0[0]*r1[0]))
                if s<=86:Evals.append(int(r0[1]*r1[1]))
            G=interp(Gvals);E=interp(Evals)
            PT=P0([int(c)*2**j for j,c in enumerate(P)])
            fac=X**8*P**8*PT**8
            Es,rem=divmod(E,fac);assert rem.is_zero() and Es.degree()==30 and Es.gcd(G).degree()==0
            leads=[];ders=[]
            for t in Y:
                s0=t*inv(2)%p;PS=int(P(s0))
                leads.append((s0**3+PS)%p)
                ders.append((s0*s0*int(P.derivative()(t))+4*s0*PS)%p)
            assert all(leads) and all(ders)
            rows.append((a,k,G.degree(),E.degree(),Es.degree(),int(G[G.degree()]),int(E[86]),int(Es[30]),math.prod(leads)%p,math.prod(ders)%p))
    assert len(rows)==20 and all(r[2:5]==(184,86,30) for r in rows)
    pr=[math.prod(r[i] for r in rows)%p for i in (5,6,7,8,9)]
    assert pr==[69,621,298,538,126]
    print('host6/7 then9/10: all20 fixed pairs; observed stage norm184, capped pooled norm86, saturated30; all gcds1',flush=True)
    print('leader products69,621,298; fixed g leader/derivative at T=P roots538,126',flush=True)
if __name__=='__main__':run(797)
