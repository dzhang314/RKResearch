"""Exact complete first11 offhost literal pair6/7 exclusion (python-flint 0.9.0)."""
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
    def csat(f):
        K,Y,P,I,b0,b1,RR,h,FH,cs,Z2,ell=f
        S=X;T=2*S;PS=P;PT=P0([int(c)*2**j for j,c in enumerate(P)])
        PK=int(P(K))
        Delta=P0([K**5*inv(4),-5*K**4*inv(4),5*K**3*inv(3)])
        vals=[]
        for z in range(4):
            ds=[(y-S)*(y-T)*(cs[i]*(RR[i]-z)%p) for i,y in enumerate(Y)]
            J=prod(ds)
            CV=math.prod(cs[i]*(RR[i]-z)%p for i in range(3))%p
            V=[sum((int(ell[i][j])*prod(ds[l] for l in range(3) if l!=i) for i in range(3)),P0([0]))
               for j in range(3)]
            VK=sum((v*K**j for j,v in enumerate(V)),P0([0]))
            H=FH*(h-z)%p*(K-S)*(K-T)
            dc=[S*T,-(S+T),P0([1])]
            hv=[P0([0]) for _ in range(5)]
            for i,a in enumerate(dc):
                for j,b in enumerate(V):hv[i+j]+=a*b
            MV=sum((v*inv(j+1) for j,v in enumerate(hv)),P0([0]))-S*(b0*T+b1)*V[0]
            FF=FH*(h-z)%p*MV*K*PK*(T-K) -(H*VK-J)*(T*I[1]-I[2])
            C=6*Delta*FF+4*K*PK*S**4*PS*CV*(I[2]-K*I[1])
            q,r=divmod(C,PS*(K-T))
            assert r.is_zero() and q.degree()<=5
            vals.append(q)
        # Interpolate in Z over the base polynomial ring; then reduce tail quadratic.
        coeff=[P0([0]) for _ in range(4)]
        for j,q in enumerate(vals):
            L=hull(i for i in range(4) if i!=j)
            L*=inv(L(j))
            for i,v in enumerate(L):coeff[i]+=q*int(v)
        qa=int(Z2[2]);qb=int(Z2[1]);qc=int(Z2[0])
        for j in (3,2):
            u=coeff[j]*inv(qa)
            coeff[j-1]-=u*qb;coeff[j-2]-=u*qc
        r0,r1=coeff[:2]
        M=r0*r0-qb*inv(qa)*r0*r1+qc*inv(qa)*r1*r1
        assert M.degree()==10
        guards=[X,P,PT,K-X,K-2*X,PT+4*P]
        assert all(M.gcd(u).degree()==0 for u in guards)
        return M,r0,r1
    # direct field polynomial operators
    def hom(f,q,Fpoly):
        return Fpoly([int(c)*q**j for j,c in enumerate(f)])
    def integral(f):
        return sum((v*inv(i+1) for i,v in enumerate(f)),f[0]*0)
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
    def gate(f,s,Z,F,Fpoly):
        K,Y,P,I,b0,b1,RR,h,FH,cs,Z2,ell=f
        def pe(poly,x):return sum((int(c)*x**i for i,c in enumerate(poly)),F(0))
        X=Fpoly.gen();T=2*s;PS=pe(P,s);PT=pe(P,T);PK=int(P(K))
        D=[cs[i]*(RR[i]-Z)*(Y[i]-s)*(Y[i]-T) for i in range(3)]
        J=math.prod(D,start=F(1))
        V=sum((math.prod((D[l] for l in range(3) if l!=i),start=F(1))*Fpoly([int(c) for c in ell[i]]) for i in range(3)),Fpoly(0))
        B=FH*(h-Z)*(K-s)*(K-T)*(X*0) # initialize with proper context
        H=FH*(h-Z)*(K-s)*(K-T)
        VK=V(K)
        PX=Fpoly([int(c) for c in P])
        B=H*(PX*VK-PK*V)-J*PX
        s2=s*s;s3=s2*s;s4=s3*s;s5=s4*s
        R=PS*X**5+(s3*X**2-2*s5)*PX \
            -5*inv(4)*(3*s+K)*(PS*X**4-(2*s-X)*s3*PX) \
            +5*inv(3)*s*(2*s+3*K)*(PS*X**3-s3*PX) \
            -5*K*s2*(PS*X**2-s2*PX)
        QN=-4*(PT+PS);QD=3*PT
        D0=PX*(X-s)*(X-T)*QD
        A=QD*R-s4*PX*(X-s)*QN
        LN=(K-s)*(K-T)*A+s4*(K-s)*PX*(X-s)*(X-T)*QN \
            +s3*D0*(K*K*inv(4)+5*K*s*inv(4)-13*s2*inv(6))
        LQ,rem=divmod(LN,(X-s)*(X-T))
        assert rem.is_zero()
        delta=K**5*inv(4)-5*K**4*s*inv(4)+5*K**3*s2*inv(3)
        G=PK*J*LQ-delta*PS*B*QD
        G,rem=divmod(G,X-K)
        assert rem.is_zero()
        return G,V,J,H,delta
    def check_rows(f,s,Z,x,y,z,V,J,H,delta,F,Fpoly):
        K,Y,P,I,b0,b1,RR,h,FH,cs,Z2,ell=f
        def pe(poly,x):return sum((int(c)*x**i for i,c in enumerate(poly)),F(0))
        T=2*s;PS=pe(P,s);PT=pe(P,T);PK=int(P(K));kk=K/s
        vx,vy,vz=x/s,y/s,z/s
        if any(t==0 for t in [x,y,z]) or any(a==b for a,b in combinations([s,T,x,y,z,F(K)],2)):
            return 'clockguard'
        if any(pe(P,t)==0 for t in [x,y,z]):return 'pguard'
        mu=-pe(P,x)/V(x)
        U=Fpoly([int(c) for c in P])+mu*V
        Dk=delta/s**5
        L=PS*Dk*(H*U(K)-mu*J)/(PK*mu*J)
        qT=-4*(1+PS/PT)*inv(3)
        lam=(L-(kk-1)*qT-kk*kk*inv(4)-5*kk*inv(4)+13*inv(6))/((kk-1)*(kk-2))
        q=lambda v:(v-1)*(lam*(v-2)+qT)
        W6=kk*kk*(2-kk)
        wh=PK/PS
        den=-L*W6-Dk
        if den==0:return 'hostguard-den'
        W7=Dk*(W6-wh)/den
        if W7==0 or W6==0 or W7==W6 or W7==wh or W6==wh:return 'hostguard'
        clocks=[F(0),F(0),F(0),F(1),F(2),F(2),kk,kk,vx,vy,vz]
        W=[F(0),F(0),F(0),F(1),F(-4),PT/PS,W6,W7,pe(P,x)/PS,pe(P,y)/PS,pe(P,z)/PS]
        u=[F(0)]*11
        u[4]=4+4*qT
        u[6]=-L*W6-Dk
        u[7]=-L*W7-Dk
        A={}
        active=[3,5,8,9]
        # all nonorigin nondirty predecessor taps, ignoring dirty2.
        def eq(i,jlist):
            v,w=clocks[i],W[i]
            m1=(v*v-w)*inv(2)
            m2=(v**3-w)*inv(3)
            m3=(v**4-(2-v)*w)*inv(4)
            ac=w*q(v)+u[i]
            m4=(v**5+(v*v-2)*w-ac)*inv(5)
            rows=[[clocks[j]**d for j in jlist] for d in (1,2,3,4)]
            rows+=[[W[j] for j in jlist],[clocks[j]*W[j] for j in jlist]]
            vals=[m1,m2,m3,m4,(1-v)*w,ac]
            return rows,vals
        for i in range(3,10):
            jlist=list(range(3,i))
            rows,vals=eq(i,jlist)
            if not jlist:
                if any(v!=0 for v in vals):return 'prefix3'
                A[i]=[]
                continue
            st,sol=lin_solve(rows,vals,F,len(jlist))
            if st!='ok':return 'prefix'+str(i)+'-'+st
            A[i]=sol
        def raw(i,d):
            jlist=range(3,i)
            if d==0:return sum((a*clocks[j]**2*W[j] for a,j in zip(A[i],jlist)),F(0))/W[i]
            if d==1:return sum((a*u[j] for a,j in zip(A[i],jlist)),F(0))/W[i]
            return (sum((a*clocks[j]**5 for a,j in zip(A[i],jlist)),F(0))-clocks[i]**6*inv(6))/W[i]
        def interp(d):
            vals=[raw(i,d) for i in active]
            v=clocks[10]
            return sum((val*math.prod(((v-clocks[j])/(clocks[i]-clocks[j]) for j in active if j!=i),start=F(1))
                        for i,val in zip(active,vals)),F(0))*W[10]
        rows,vals=eq(10,list(range(3,10)))
        rows.extend([[clocks[j]**2*W[j] for j in range(3,10)],[u[j] for j in range(3,10)],
                     [clocks[j]**5 for j in range(3,10)]])
        vals.extend([interp(0),interp(1),interp(2)+clocks[10]**6*inv(6)])
        st,sol=lin_solve(rows,vals,F,7)
        return 'row10-'+st
    counts={}; leaders=[]; factors_by_degree={}
    for a in R:
        for k in R:
            if a==k:continue
            f=fixed(a,k); M,r0,r1=csat(f)
            leaders.append(int(M[M.degree()]))
            if M.gcd(r1).degree()!=0:return {'r1-guard':(a,k)}
            leading,factors=M.factor()
            restored=P0([leading])
            for irr,mult in factors:
                restored*=irr**mult
                d=irr.degree()
                assert (pow(X,p**d,irr)-X)%irr==0
                for q in range(2,d+1):
                    if d%q==0 and all(q%i for i in range(2,int(q**0.5)+1)):
                        assert irr.gcd(pow(X,p**(d//q),irr)-X).degree()==0
            assert restored==M
            for irr,mult in factors:
                d=irr.degree()
                factors_by_degree[d]=factors_by_degree.get(d,0)+1
                F=fq_default_ctx(p,12*d,'j',fq_type='FQ_NMOD')
                Pq=fq_default_poly_ctx(F)
                fpol=Pq([int(c) for c in irr])
                ss=fpol.roots()
                assert len(ss)==d and all(m==1 and fpol(v)==0 for v,m in ss)
                s=ss[0][0] # all conjugates over Fp equivalent
                pe=lambda poly:sum((int(c)*s**i for i,c in enumerate(poly)),F(0))
                Z=-pe(r0)/pe(r1)
                assert sum((int(c)*Z**i for i,c in enumerate(f[-2])),F(0))==0
                G,V,J,H,delta=gate(f,s,Z,F,Pq)
                if G.degree()!=2:return {'linear-leading':(a,k,d,G.degree())}
                Xroots=G.roots()
                if sum(m for x,m in Xroots)!=2 or any(G(x)!=0 for x,m in Xroots):return {'splitx':(a,k,d)}
                for x,m in Xroots:
                    if V(x)==0:return {'Vx':(a,k,d)}
                    P= f[2];px=sum((int(c)*x**i for i,c in enumerate(P)),F(0))
                    if px==0:return {'Px':(a,k,d)}
                    mu=-px/V(x)
                    U=Pq([int(c) for c in P])+mu*V
                    q,rem=divmod(U,Pq.gen()-x)
                    assert rem.is_zero() and q.degree()==2
                    Yroots=q.roots()
                    if sum(mm for y,mm in Yroots)!=2 or any(q(y)!=0 for y,mm in Yroots):return {'splity':(a,k,d)}
                    for y,mm in Yroots:
                        z=-q[1]-y
                        st=check_rows(f,s,Z,x,y,z,V,J,H,delta,F,Pq)
                        counts[st]=counts.get(st,0)+d*mult*m*mm
                        if verbose and st not in ('row10-inconsistent',):
                            print(a,k,d,st,flush=True)
                        if stop_first and ('guard' in st or st.endswith('-rank') or st.endswith('-ok')):
                            return counts
    print('fixed norm leader product',math.prod(leaders)%p,'irreducible factor counts',sorted(factors_by_degree.items()),flush=True)
    assert len(leaders)==20 and math.prod(leaders)%p==665
    assert sorted(factors_by_degree.items())==[(1,25),(2,22),(3,4),(4,13),(5,1),(6,1),(8,2),(10,4)]
    return counts

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('p',type=int,nargs='?',default=797)
    parser.add_argument('--verbose',action='store_true')
    parser.add_argument('--stop-first',action='store_true')
    args=parser.parse_args()
    assert args.p==797 and all(args.p%i for i in range(2,29))
    result=run(args.p,args.verbose,args.stop_first)
    assert result=={'row10-inconsistent':800},result
    print('mod797 all20 ordered fixed pairs, degree10 norm, all guards and active4 orientation gcds1',flush=True)
    print('800 exact residue clock chronologies: all stages3..9 full column rank and consistent; row10 rank7, augmented rank8',flush=True)
