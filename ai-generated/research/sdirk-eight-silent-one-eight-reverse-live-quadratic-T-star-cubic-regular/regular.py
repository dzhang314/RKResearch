"""True division by z and complete finite/infinite quadratic cofactor scales."""
from projection import *
from recover import divdiff,recover
from tail_grade5 import pole_grade5

def setup(fib,M,D):
    p,u0,K,FP,ga,th,z,fp,e0,e1,e2=fib
    fz=frame(p,u0,ga,th,z,K,FP);X=FP.gen()
    MM=[[fz(c)[0] for c in row] for row in M]
    r,ids,_=rank(MM,K,3);assert r==2
    C=cprod(MM[ids[0]],MM[ids[1]])
    assert any(c!=0 for c in C) and all(sum((a*b for a,b in zip(C,row)),K(0))==0 for row in MM)
    HV,data=D
    S,F,RH=[sum((a*fz(v[j]) for a,v in zip(C,data)),FP(0)) for j in range(3)]
    d2,d1,d0,l0,l1,B0,K0,Qh,*_=gauge()
    g2=fz(d2)[0];x=1-ga;c=x-K(u0)*ga;k=K(1+2*u0-u0*u0)
    B=fz(B0);Qp=fz(Qh);L4p=fz(ev(L4,s))
    Bx=evalp(B,x,K)
    assert ga!=0 and g2!=0 and Bx!=0 and k!=0 and c!=x
    N4=B*Qp/g2;N6=N4*(X-x)*(X-c)
    Y=X/ga;H=(-Y**3+9*Y*Y-18*Y+6)/8
    J,rem=divmod(ga*Bx*S-H*F,N4)
    assert not rem and J.degree()<=1
    ds=(ga*ga*fz(d0)[0]-th)/(ga*ga)
    E=(8*Y-56)*ds-9*(fz(l0)[0]+fz(l1)[0]*Y)
    M0=-9*L4p-ds*(Y**4-16*Y**3+72*Y*Y-96*Y+24)
    P6=ga**4*E*J+9*g2*F
    Pp=P6.gcd(ga*Bx*E*S-M0*F).gcd(Bx*M0*RH+ga*E*fz(HV)[0]*F*L4p)
    print('regular initial geometry',fp,'theta,z',th,z,
          'S,F degree',S.degree(),F.degree(),'gcd',S.gcd(F).degree(),
          'tail S,F units',[evalp(P,v,K)!=0 for P in (S,F) for v in (x,c)],
          'paid sixth degree,gcd',P6.degree(),Pp.degree(),flush=True)
    return (p,u0,K,FP,fp,S,F,z,x,c,k,N6,P6,Pp,N4,ga,ds,Qp,B,L4p,E,M0,fz(l0)[0],fz(l1)[0],J)

def nmat(S,D7,x,c,k,K,P,U0,R,mode):
    # D8 = X D7 - c7 D7, and μ' absorbs the genuine T normalization.
    X=P.gen()
    W=divdiff(S,X,K)
    q=lambda V:S*divdiff(V,X,K)-V*W
    P0,P1=q(X*D7),-q(D7)
    zero=P(0)
    fs=(-U0*U0,-2*U0*R,-R*R) if mode=='finite' else (-R*R,zero,zero)
    M=[]
    for i in range(max(P0.degree(),P1.degree(),*(F.degree() for F in fs))+1):
        M.append([P(P0[i]),P(P1[i]),P([F[i] for F in fs])])
    a,b=evalp(S,x,K),evalp(S,c,K)
    # Divide only by true nonzero z, not by a derivative or residue clock gap.
    def deriv(F):
        V=F.derivative()
        return k*k*a*evalp(V,c,K)-4*b*evalp(V,x,K)
    M.append([P(deriv(X*D7)),P(-deriv(D7)),P(0)])
    return M

def determinants(M,P):
    q=P(0);piv=[]
    for i,j,k in combinations(range(len(M)),3):
        a,b,c=[M[t] for t in (i,j,k)]
        v=sum(((a[i1]*b[j1]-a[j1]*b[i1])*c[k1] for i1,j1,k1 in ((0,1,2),(1,2,0),(2,0,1))),P(0))
        q=q.gcd(v)
        if v:piv.append((i,j,k))
        if q==1:break
    return q,piv

def regular(D):
    p,u0,K,FP,fp,S,F,z,x,c,k,N6,P6,Pp,N4,ga,ds,Qp,B,L4p,E,M0,L0,L1,J=D
    if F or z!=0:return 'unresolved prior scale not zero'
    assert P6.degree()==2 and Pp.degree()==2
    X=FP.gen()
    sx,sc=evalp(S,x,K),evalp(S,c,K)
    assert sx!=0 and sc!=0
    U0=(sx*(c-X)+(2*sc/k)*(X-x))/(c-x)
    R=(X-x)*(X-c)
    sts=Counter()
    roots=Pp.factor()[1]
    assert len(roots)==2 and all(v.degree()==1 and e==1 for v,e in roots)
    for v,e in roots:
        if v.degree()!=1:
            print('regular sixth nonlinear residue',fp,v,flush=True)
            sts['unresolved nonlinear sixth']+=1
            continue
        clock=zroot(v)
        D7=N6*(X-clock)
        print('normalized exact regular sixth field',fp,'v',clock,'multiplicity',e,
              'literal intersections',[evalp(V,clock,K)==0 for V in (X-x,X-c,N4)],flush=True)
        ff,fi=determinants(nmat(S,D7,x,c,k,K,FP,U0,R,'finite'),FP)
        ifin,pi=determinants(nmat(S,D7,x,c,k,K,FP,U0,R,'infinite'),FP)
        print('cofactor scalar valuation audit',fp,clock,'finite',ff,'pivots',fi,
              'nonintegral gcd',ifin,'pivots',pi,flush=True)
        if ff==ifin==1:
            assert evalp(E,clock,K)==0 and evalp(J,clock,K)!=0
            sts['excluded both ratio scales']+=1
            continue
        def dd(Q):
            Rr=Q.derivative()
            return k*k*sx*evalp(Rr,c,K)-4*sc*evalp(Rr,x,K)
        f0,f1=dd(D7),dd(X*D7)
        jv,ev=evalp(J,clock,K),evalp(E,clock,K)
        print('regular derivative and paid sixth units',fp,clock,'J,E',jv,ev,'seventh affine',f0,f1,flush=True)
        if f0==0 or ev==0:
            sts['unresolved actual seventh or sixth leader']+=1
            continue
        w=f1/f0
        assert jv==0 and w==K(1)+K(727)*ga
        print('forced actual seventh residue',fp,w,'S at seventh',evalp(S,w,K),flush=True)
        if evalp(S,w,K)==0:
            sts['unresolved actual seventh amplitude scale']+=1
            continue
        h6=evalp(M0,clock,K)/ev
        out=pole_grade5(ga,Qp,K,p,clock,w,h6,L0,L1,ds)
        print('pole-scaled actual F5',fp,clock,w,dict(out),flush=True)
        if out=={'excluded by pole-scaled actual F5 rank':4}:
            sts['excluded pole-scaled F5']+=1
        else:
            sts['unresolved pole-scaled F5']+=1
    print('regular scale census',fp,dict(sts),flush=True)
    return 'excluded' if all(a.startswith('excluded') for a in sts) else 'unresolved'

if __name__=='__main__':
    M,D,Gu,Sn,res=data_for(())
    assert len(res)==12
    old=0; new=[]
    for fib in res:
        d=setup(fib,M,D)
        p,u0,K,FP,fp,S,F,z,x,c,k,N6,*_=d
        state,_=recover(S,F,N6,K,FP,x,c,k)
        if state=='inconsistent':
            old+=1
        else:
            assert state=='rank drop'
            assert fib[-3:]==(1,1,1)
            new.append(d)
    assert old==9 and sorted(d[4].degree() for d in new)==[1,7,19]
    print('complete no-guard partition:',old,'old monic and new degrees',[d[4].degree() for d in new],flush=True)
    A=Counter(regular(d) for d in new)
    assert A=={'excluded':3}
    print('complete regular V/z census',dict(A),flush=True)
