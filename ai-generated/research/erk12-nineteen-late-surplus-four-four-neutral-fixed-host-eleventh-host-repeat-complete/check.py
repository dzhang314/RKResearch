"""Exact complete remaining first11 onhost-repeat inlet exclusions (python-flint 0.9.0)."""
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


    def lin_solve(rows, rhs, F, n):
        """Return status and unique solution; reject rank-deficient residue charts."""
        B=[list(r)+[b] for r,b in zip(rows,rhs)]
        piv=[];i=0
        for j in range(n):
            k=next((k for k in range(i,len(B)) if B[k][j]!=0),None)
            if k is None:continue
            B[i],B[k]=B[k],B[i]
            d=B[i][j]
            B[i]=[v/d for v in B[i]]
            for k in range(len(B)):
                if k==i:continue
                v=B[k][j]
                if v!=0:B[k]=[a-v*b for a,b in zip(B[k],B[i])]
            piv.append(j);i+=1
        if any(all(v==0 for v in r[:n]) and r[n]!=0 for r in B):
            return ('inconsistent' if len(piv)==n else 'inconsistent-rank'+str(len(piv))),None
        if len(piv)<n:return 'rank',None
        out=[F(0)]*n
        for i,j in enumerate(piv):out[j]=B[i][-1]
        return 'ok',out

    F=fq_default_ctx(p,48,'j',fq_type='FQ_NMOD')
    Q=fq_default_poly_ctx(F); Xf=Q.gen()
    def ip(f):return sum((u*inv(i+1) for i,u in enumerate(f)),F(0))
    def comp(f,s):return Q([u*s**i for i,u in enumerate(f)])
    def heads(Dc,s,K):
        Dhat=comp(Dc,F(s))*inv(s)**2
        DK=Dhat(2)
        b=-1/(3*DK)
        c0=(F(inv(3))-Dhat.derivative()(2)*b)/DK
        J0=Dhat*(b+c0*(Xf-2))
        q0,rem=divmod(J0+inv(3),Xf-2);assert rem.is_zero()
        Q0=7*inv(3)-2*Xf+q0
        QL=Dhat/DK
        return Q0,QL,Dhat
    def check_rows(f,s,r,theta,x,y,z,PS,PK,V,J,Fhull,DD,Q0,QL,mu,which,r2=None,duplicate=False):
        K,Y,P,I,b0,b1,RR,h,FH,cs,Z2,ell=f
        pQ=Q([int(c) for c in P])
        U=pQ+mu*V
        L=PS*DD*(Fhull*U(K)-mu*J)/(PK*mu*J)
        qq=Q0+L*QL
        pi=F(PK)/PS
        W4=F(-4);dn=-L*W4-DD
        if dn==0:return 'hostguardden'
        W5=DD*(W4-pi)/dn
        if W5==0 or W5==W4 or W5==pi or W4==pi:return 'hostguard'
        labels=[F(s),F(K),F(K),r,r2,x,y,z] if which==3 else [F(s),F(K),F(K),theta if which==6 else r,r if which==6 else theta,x,y,z]
        if any(v==0 for v in labels) or any(a==b for a,b in combinations(([F(s),F(K),r,r2,x,y,z] if which==3 else ([F(s),F(K),r,x,y,z] if duplicate else [F(s),F(K),r,theta,x,y,z])),2)):
            return 'clockguard'
        clocks=[F(0),F(0),F(0)]+[v/s for v in labels]
        W=[F(0),F(0),F(0),F(1),W4,W5]
        Wsil=(theta/s)**2*(2-theta/s);Wr=pQ(r)/PS
        W+=([Wr,pQ(r2)/PS] if which==3 else ([Wsil,Wr] if which==6 else [Wr,Wsil]))+[pQ(v)/PS for v in (x,y,z)]
        if any(W[i]==0 for i in range(3,11)):return 'wguard'
        if Wsil==pQ(theta)/PS:return 'zguard'
        u=[F(0)]*11
        u[4]=-L*W4-DD;u[5]=-L*W5-DD
        vv=theta/s;Ds=vv**5*inv(4)-5*vv**4*inv(4)+5*vv**3*inv(3)
        u[which]=-(qq(vv)+vv**2*inv(4)+5*vv*inv(4)-13*inv(6))*Wsil-Ds
        A={}
        def eq(i,jlist):
            v,w=clocks[i],W[i]
            m1=(v*v-w)*inv(2);m2=(v**3-w)*inv(3);m3=(v**4-(2-v)*w)*inv(4)
            ac=w*qq(v)+u[i];m4=(v**5+(v*v-2)*w-ac)*inv(5)
            rows=[[clocks[j]**d for j in jlist] for d in (1,2,3,4)]
            rows+=[[W[j] for j in jlist],[clocks[j]*W[j] for j in jlist]]
            return rows,[m1,m2,m3,m4,(1-v)*w,ac]
        for i in range(3,10):
            jj=list(range(3,i));rows,vals=eq(i,jj)
            if not jj:
                if any(v!=0 for v in vals):return 'prefix3'
                A[i]=[];continue
            st,sol=lin_solve(rows,vals,F,len(jj))
            if st!='ok':return 'prefix'+str(i)+'-'+st
            A[i]=sol
        active=[6,7,8,9] if which==3 else [3,7 if which==6 else 6,8,9]
        def raw(i,d):
            jj=range(3,i)
            if d==0:return sum((a*clocks[j]**2*W[j] for a,j in zip(A[i],jj)),F(0))/W[i]
            if d==1:return sum((a*u[j] for a,j in zip(A[i],jj)),F(0))/W[i]
            return (sum((a*clocks[j]**5 for a,j in zip(A[i],jj)),F(0))-clocks[i]**6*inv(6))/W[i]
        def interp(d):
            vals=[raw(i,d) for i in active];v=clocks[10]
            return sum((val*math.prod(((v-clocks[j])/(clocks[i]-clocks[j]) for j in active if j!=i),start=F(1))
                        for i,val in zip(active,vals)),F(0))*W[10]
        rows,vals=eq(10,list(range(3,10)))
        rows.extend([[clocks[j]**2*W[j] for j in range(3,10)],[u[j] for j in range(3,10)],
                     [clocks[j]**5 for j in range(3,10)]])
        vals.extend([interp(0),interp(1),interp(2)+clocks[10]**6*inv(6)])
        st,sol=lin_solve(rows,vals,F,7)
        return 'row10-'+st

    def pmul(a,b):
        c=[Q(0) for _ in range(len(a)+len(b)-1)]
        for i,u in enumerate(a):
            for j,w in enumerate(b):c[i+j]+=u*w
        return c
    def pe(a,x):return sum((u*x**i for i,u in enumerate(a)),Q(0))
    def integq(a):return sum((u*inv(i+1) for i,u in enumerate(a)),Q(0))
    counts={};leaders=[];stleaders=[]
    for a in R:
        for k in R:
            if a==k:continue
            f=fixed(a,k);K,Y,P,I,b0,b1,RR,h,FH,cs,Z2,ell=f
            s=K*inv(2)%p;PS=int(P(s));PK=int(P(K));pQ=Q([int(c) for c in P])
            g=Q([-s*s*int(P[0]),-s*(s*int(P[1])+int(P[0])),s**3+PS])
            rr=g.roots();zz=Q([int(c) for c in Z2]).roots()
            assert len(rr)==len(zz)==2
            for r,m in rr:
                Dc=(Xf-s)*(Xf-r);DK=Dc(K)
                Rh=Xf**2*(K-Xf)*inv(s)**3
                hh,rem=divmod(pQ-PS*Rh,Dc);assert rem.is_zero()
                for Z,n in zz:
                    W=[cs[i]*(RR[i]-Z)*Dc(Y[i]) for i in range(3)];J=math.prod(W,start=F(1))
                    V=sum((math.prod((W[j] for j in range(3) if j!=i),start=F(1))*Q([int(c) for c in ell[i]]) for i in range(3)),Q(0))
                    ph=FH*(h-Z);Fhull=ph*DK;B=Fhull*V(K)-J
                    ac=1/(3*DK)+s*Dc.derivative()(K)/(3*DK*DK)
                    T0=ph*(Xf*(Xf-K)*ip(Dc*V)-(Xf-K)*(b0*Xf+b1)*(Dc*V)[0])-B*Xf*(Xf*I[1]-I[2])/(K*F(PK))
                    DD=F(4)*inv(3)
                    C=DD*hh*T0+(I[2]-K*I[1])*(-DD*ph*V+Rh*DD*B*PS/(DK*PK)+Rh*J*ac+J*Xf**2/(3*s*s*DK))
                    C,rem=divmod(C,Xf*(Xf-K));assert rem.is_zero()
                    if C.degree()!=1:return {'silentlead':(a,k)}
                    leaders.append(int(C[1].norm()))
                    theta=-C[0]/C[1]
                    if any(theta==v for v in [0,s,r,K]) or hh(theta)==0:return {'silentguard':(a,k)}
                    Q0,QL,Dhat=heads(Dc,s,K)
                    PX=comp(pQ,F(s));VX=comp(V,F(s))
                    BX=Fhull*(PX*V(K)-PK*VX)-J*PX
                    JS=Q([0,0,0,4*inv(3),-1,inv(5)])
                    G=PK*J*PS*JS+PK*J*PX*(Xf**2*inv(5)+Xf-26*inv(15)+4*inv(5)*Q0)+4*inv(5)*PS*DD*BX*QL
                    G,rem=divmod(G,Dhat*(Xf-2));assert rem.is_zero()
                    if G.degree()!=2:return {'stagelead':(a,k,G.degree())}
                    stleaders.append(int(G[2].norm()))
                    xs=G.roots()
                    if sum(m for x,m in xs)!=2:return {'stage-split':(a,k)}
                    for x0,mx in xs:
                        x=s*x0
                        if pQ(x)==0 or V(x)==0:return {'stageguard':(a,k)}
                        mu=-pQ(x)/V(x)
                        U=pQ+mu*V
                        q,rem=divmod(U,Xf-x);assert rem.is_zero() and q.degree()==2
                        ys=q.roots()
                        if sum(m for y,m in ys)!=2:return {'next-split':(a,k)}
                        for y,my in ys:
                            z=-q[1]-y
                            for which in (6,7):
                                st=check_rows(f,s,r,theta,x,y,z,PS,PK,V,J,Fhull,DD,Q0,QL,mu,which)
                                counts[st]=counts.get(st,0)+mx*my
    print('distinct silent6/7',len(leaders),math.prod(leaders)%p,math.prod(stleaders)%p,counts,flush=True)
    assert len(leaders)==80 and math.prod(leaders)%p==16 and math.prod(stleaders)%p==472 and counts=={'row10-inconsistent':640}
    counts={};leaders=[];stleaders=[]
    for a in R:
        for k in R:
            if a==k:continue
            f=fixed(a,k);K,Y,P,I,b0,b1,RR,h,FH,cs,Z2,ell=f
            s=K*inv(2)%p;PK=int(P(K));pQ=Q([int(c) for c in P]);v=Xf
            qv=pQ+v*v*(K-v)
            Dc0=[-int(P[0])*v*(K-v),(v-K)*(int(P[1])*v+int(P[0])),qv]
            DK=pe(Dc0,K);dd=pe([Dc0[1],2*Dc0[2]],K)
            for Z,m in Q([int(c) for c in Z2]).roots():
                ai=[cs[i]*Y[i]**2*(K-Y[i])*(RR[i]-Z) for i in range(3)]
                AZ=math.prod(ai,start=F(1))
                U=[sum((math.prod((ai[j] for j in range(3) if j!=i),start=F(1))*(v-Y[i])*int(ell[i][d])
                        for i in range(3)),Q(0)) for d in range(3)]
                ph=FH*(h-Z);B=ph*DK*pe(U,K)-pQ*AZ
                HH=pmul(Dc0,U)
                T0=ph*(s*(s-K)*integq(HH)-(s-K)*(b0*s+b1)*HH[0])-B*s*(s*I[1]-I[2])*inv(K)*inv(PK)
                C=4*v*v*PK*PK*(s-v)*T0+(I[2]-K*I[1])*(-4*ph*pe(U,s)*v**4*(K-v)*PK*PK+4*s**3*pQ*B+pQ*AZ*(K-v)*(2*v*v*PK+s*dd))
                C,rem=divmod(C,v*v*pQ);assert rem.is_zero()
                if C.degree()!=1:return {'vlead':(a,k)}
                leaders.append(int(C[1].norm()))
                vv=-C[0]/C[1]
                if any(g(vv)==0 for g in [v,v-K,v-s,pQ,qv,pe(Dc0,s)]):return {'vguard':(a,k)}
                PS=s**3*pQ(vv)/(vv*vv*(K-vv))
                if PS==pQ(s):return {'silentguard':(a,k)}
                Dc=Q([u(vv)/qv(vv) for u in Dc0])
                rr=Dc.roots()
                if len(rr)!=2:return {'confroot':(a,k)}
                # use monic Dc for all actual P-pool scalar data
                D=[cs[i]*(RR[i]-Z)*Dc(Y[i]) for i in range(3)];J=math.prod(D,start=F(1))
                V=sum((math.prod((D[j] for j in range(3) if j!=i),start=F(1))*Q([int(c) for c in ell[i]]) for i in range(3)),Q(0))
                Fhull=ph*Dc(K);DD=F(4)*inv(3)
                Q0,QL,Dhat=heads(Dc,s,K)
                PX=comp(pQ,F(s));VX=comp(V,F(s));BX=Fhull*(PX*V(K)-PK*VX)-J*PX
                JS=Q([0,0,0,4*inv(3),-1,inv(5)])
                G=PK*J*PS*JS+PK*J*PX*(Xf**2*inv(5)+Xf-26*inv(15)+4*inv(5)*Q0)+4*inv(5)*PS*DD*BX*QL
                G,rem=divmod(G,Dhat*(Xf-2));assert rem.is_zero()
                if G.degree()!=2:return {'stagelead':(a,k)}
                stleaders.append(int(G[2].norm()))
                xs=G.roots()
                if sum(m for x,m in xs)!=2:return {'stage-split':(a,k)}
                for x0,mx in xs:
                    x=s*x0
                    if pQ(x)==0 or V(x)==0:return {'stageguard':(a,k)}
                    mu=-pQ(x)/V(x)
                    UM=pQ+mu*V;q,rem=divmod(UM,Xf-x);assert rem.is_zero() and q.degree()==2
                    ys=q.roots()
                    if sum(m for y,m in ys)!=2:return {'next-split':(a,k)}
                    for y,my in ys:
                        z=-q[1]-y
                        for r,mr in rr:
                            r2=-Dc[1]-r
                            st=check_rows(f,s,r,F(s),x,y,z,PS,PK,V,J,Fhull,DD,Q0,QL,mu,3,r2)
                            counts[st]=counts.get(st,0)+mx*my*mr
    print('silent3',len(leaders),math.prod(leaders)%p,math.prod(stleaders)%p,counts,flush=True)
    assert len(leaders)==40 and math.prod(leaders)%p==743 and math.prod(stleaders)%p==265 and counts=={'row10-inconsistent':320}
    counts={};leaders=[];stleaders=[]
    for a in R:
        for k in R:
            if a==k:continue
            f=fixed(a,k);K,Y,P,I,b0,b1,RR,h,FH,cs,Z2,ell=f
            s=K*inv(2)%p;PS=int(P(s));PK=int(P(K));Pq=Q([int(c) for c in P]);v=Xf
            Dc0=[s*v,-(s+v),Q(1)]
            Dt=v**5*inv(4)*inv(s)**5-5*v**4*inv(4)*inv(s)**4+5*v**3*inv(3)*inv(s)**3
            for Z,m in Q([int(c) for c in Z2]).roots():
                d=[cs[i]*(RR[i]-Z)*pe(Dc0,Y[i]) for i in range(3)]
                JP=math.prod(d,start=Q(1));C0=math.prod((cs[i]*(RR[i]-Z) for i in range(3)),start=F(1))
                assert JP==PS*Pq*C0
                V0=[sum((math.prod((d[j] for j in range(3) if j!=i),start=Q(1))*int(ell[i][n])
                        for i in range(3)),Q(0)) for n in range(3)]
                ph=FH*(h-Z);B=ph*pe(Dc0,K)*pe(V0,K)-JP
                HH=pmul(Dc0,V0)
                T0=ph*(v*(v-K)*integq(HH)-(v-K)*(b0*v+b1)*HH[0])-B*v*(v*I[1]-I[2])*inv(K)*inv(PK)
                C=4*inv(3)*T0+Dt*(I[2]-K*I[1])*PS*C0
                C,rem=divmod(C,v*(v-K));assert rem.is_zero()
                if C.degree()!=3:return {'theta-degree':(a,k)}
                leaders.append(int(C[3].norm()))
                ts=C.roots()
                if sum(m for t,m in ts)!=3:return {'theta-split':(a,k)}
                for theta,mt in ts:
                    if theta in (0,s,K) or Pq(theta)==0:return {'theta-guard':(a,k)}
                    t=theta/s; W=Pq(theta)/PS
                    if W==t*t*(2-t):return {'theta-zguard':(a,k)}
                    Dc=(Xf-s)*(Xf-theta)
                    d=[cs[i]*(RR[i]-Z)*Dc(Y[i]) for i in range(3)];J=math.prod(d,start=F(1))
                    V=sum((math.prod((d[j] for j in range(3) if j!=i),start=F(1))*Q([int(c) for c in ell[i]]) for i in range(3)),Q(0))
                    Fhull=ph*Dc(K);DD=F(4)*inv(3)
                    cq=-Dt(theta)/W-t*t*inv(4)-5*t*inv(4)+13*inv(6)
                    Q0=cq*(Xf-1)*(Xf-2)/((t-1)*(t-2))-DD*(Xf-1)*(Xf-t)/(2-t)
                    QL=(Xf-1)*(Xf-t)/(2-t)
                    PX=comp(Pq,F(s));VX=comp(V,F(s));BX=Fhull*(PX*V(K)-PK*VX)-J*PX
                    Pi=PX/PS
                    m1=(Xf**2-Pi)*inv(2);m2=(Xf**3-Pi)*inv(3);m3=(Xf**4-(2-Xf)*Pi)*inv(4)
                    G=PK*J*PS*(Xf**5+Pi*(Xf**2-2-Q0)-5*((3+t)*m3-(2+3*t)*m2+2*t*m1))-PS*DD*BX*QL
                    G,rem=divmod(G,(Xf-1)*(Xf-2)*(Xf-t));assert rem.is_zero()
                    if G.degree()!=2:return {'stagelead':(a,k)}
                    stleaders.append(int(G[2].norm()))
                    xs=G.roots()
                    if sum(m for x,m in xs)!=2:return {'stage-split':(a,k)}
                    for x0,mx in xs:
                        x=s*x0
                        if Pq(x)==0 or V(x)==0:return {'stageguard':(a,k)}
                        mu=-Pq(x)/V(x)
                        UM=Pq+mu*V;q,rem=divmod(UM,Xf-x);assert rem.is_zero() and q.degree()==2
                        ys=q.roots()
                        if sum(m for y,m in ys)!=2:return {'ysplit':(a,k)}
                        for y,my in ys:
                            z=-q[1]-y
                            st=check_rows(f,s,theta,theta,x,y,z,PS,PK,V,J,Fhull,DD,Q0,QL,mu,6,duplicate=True)
                            counts[st]=counts.get(st,0)+mt*mx*my
    print('silent6 duplicate7',len(leaders),math.prod(leaders)%p,math.prod(stleaders)%p,counts,flush=True)
    assert len(leaders)==40 and math.prod(leaders)%p==36 and math.prod(stleaders)%p==315 and counts=={'row10-inconsistent':480}
    return True
if __name__=='__main__':assert run(797) is True
