"""Only the two reduced Q_h(x) contacts and their true monic ordinary system."""
from pathlib import Path
import sys

sibling = (Path(__file__).resolve().parent.parent /
           "sdirk-eight-silent-one-eight-reverse-live-quadratic-T-star-cubic-symmetric-finite")
if sibling.is_dir():
    sys.path.insert(0, str(sibling))

from sixth_local import *
from recover import solve_full
from collections import Counter

BEZ=[]

def rows_rank(rows,K,width):
    R=[];piv=[];inds=[]
    for i,row in enumerate(rows):
        rr=list(row[:width])
        for v,j in zip(R,piv):
            q=rr[j]
            rr=[a-q*b for a,b in zip(rr,v)]
        j=next((j for j,v in enumerate(rr) if v!=0),None)
        if j is not None:
            z0=rr[j]
            R.append([a/z0 for a in rr]);piv.append(j);inds.append(i)
    return len(R),tuple(piv),tuple(inds)

def form_fibres(P,Gu,Sn,F,GG,p,u0,wanted):
    for fp,ee in GG.factor()[1]:
        K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,fp.coeffs()))),var='G')
        Z=fq_default_poly_ctx(K);Ga=K.gen()
        w=frame(p,u0,Ga,K(0),K(0),K,Z)
        T1=[w(v,0) for v in P.values()]
        assert any(f.degree()==q.degrees()[0] for f,q in zip(T1,P.values()))
        Th=foldmax(Z,T1)
        qf=Th.factor()[1]
        assert len(qf)==1 and qf[0][0].degree()==1
        for qq,n in qf:
            theta=zroot(qq)
            w=frame(p,u0,Ga,theta,K(0),K,Z)
            guards=tuple(n for g,n in zip(Gu,Sn) if w(g)[0]==0)
            if guards!=wanted:continue
            rr=[w(a,3) for a in F.values()]
            assert any(a.degree()==b.degrees()[3] for a,b in zip(rr,F.values()))
            R=foldmax(Z,rr)
            if R==1:continue
            assert len(R.factor()[1])==1 and R.factor()[1][0][0].degree()==1
            for ff,rr0 in R.factor()[1]:
                zr=zroot(ff)
                yield (K,Z,Ga,theta,zr,fp,ee,n,rr0)

def case(fib,MM,deps,p,u0,lab):
    K,FP,gv,theta,zr,ff,gamma_mult,theta_mult,z_mult=fib
    fz=frame(p,u0,gv,theta,zr,K,FP)
    A=[[fz(a)[0] for a in row] for row in MM]
    r,pl,idx=rows_rank(A,K,3)
    assert r==2
    I=cprod(A[idx[0]],A[idx[1]])
    assert any(a!=0 for a in I) and all(sum((a*b for a,b in zip(I,row)),K(0))==0 for row in A)
    HV,data=deps
    S,F,LH=[sum((a*fz(D[j]) for a,D in zip(I,data)),FP(0)) for j in range(3)]
    # LH=H_*R and F=gamma B(x)T.
    X=FP.gen()
    d2,d1,d0,L0,L1,B0,K0,Qh,*_=gauge()
    B=fz(B0);Qp=fz(Qh);ell=fz(ev(L4,s))
    xv=K(1)-gv;cv=xv-gv*K(u0);kv=K(1+2*u0-u0*u0)
    assert gv!=0 and Qp.degree()==2 and fz(HV)[0]!=0
    d20=fz(d2)[0];Bx=polynomial_at_field(B,xv)
    assert d20!=0 and Bx!=0 and kv!=0
    N4=B*Qp/d20
    N6=N4*(X-xv)*(X-cv)
    V=X/gv; HH=(-V**3+9*V*V-18*V+6)/8
    J,rem=divmod(gv*Bx*S-HH*F,N4)
    assert not rem and J.degree()<=1
    DS=(gv*gv*fz(d0)[0]-theta)/(gv*gv)
    m0,m1=fz(L0)[0],fz(L1)[0]
    E=(8*V-56)*DS-9*(m0+m1*V)
    M=-9*ell-DS*(V**4-16*V**3+72*V*V-96*V+24)
    P6=gv**4*E*J+9*d20*F
    H0=fz(HV)[0]
    paid=P6.gcd(gv*Bx*E*S-M*F).gcd(Bx*M*LH+gv*E*H0*F*ell)
    # The independent monic equations, even if two distinct source clocks reduce together.
    L=nodal_matrix(S,F,N6,K,FP,xv,cv,kv)
    rs=rows_rank(L,K,3);ra=rows_rank(L,K,4)
    state,W=recover(S,F,N6,K,FP,xv,cv,kv)
    tails=tuple(polynomial_at_field(A,v)!=0 for A in (S,F) for v in (xv,cv))
    print('physical contact mode',lab,ff, 'theta,z',theta,zr,'mult',gamma_mult,theta_mult,z_mult,
          'nodal ranks',rs,ra,'state',state,'shape degrees',S.degree(),F.degree(),
          'shape gcd',S.gcd(F).degree(),'tail units',tails,'paid sixth',P6.degree(),paid.degree(),
          'Qx,Qc',polynomial_at_field(Qp,xv),polynomial_at_field(Qp,cv),flush=True)
    assert state=='solved' and rs[0]==ra[0]==3 and rs[2]==(0,1,2)
    assert W.degree()==2 and P6.degree()==2 and W.gcd(P6)==1
    g0,E0,E1=W.xgcd(P6)
    assert g0==1 and W*E0+P6*E1==1
    mode,sol=solve_full([r[:] for r in L],K,3)
    assert mode=='solved' and W==X*X+sol[0]*X+sol[1]
    ints=lambda z:list(map(int,z))
    BEZ.append((int(gv),[ints(L[i]) for i in rs[2]],ints(sol),
                ints(W.coeffs()),ints(P6.coeffs()),ints(E0.coeffs()),ints(E1.coeffs())))
    paid=paid.gcd(W)
    assert paid==1
    print('monic residual',W,'after true sixth',paid,flush=True)
    return 'excluded monic sixth'


def serialize():
    assert len(BEZ)==2
    print('BEGIN LEAN QX VECTORS',flush=True)
    for r in sorted(BEZ):
        print('  ⟨'+', '.join(map(str,r))+'⟩,',flush=True)
    print('END LEAN QX VECTORS',flush=True)

if __name__=='__main__':
    P,Gu,Sn,F,M,D=prim()
    p,u0=977,754
    q3=fmpq_poly([2,-1,-4,1])
    assert q3.factor()[1]==[(q3,1)] and fmpz(p).is_prime()
    assert (u0**3-4*u0*u0-u0+2)%p==0 and (3*u0*u0-8*u0-1)%p!=0
    ordg_bound(P[(1,2,3)],P[(1,2,4)],112)
    res=preliminary(P,Gu,Sn,p,u0)
    assert res.degree()==240
    for I in combinations(range(len(M)),3):
        if I not in F:
            q=minor(M,I)
            if q:F[I]=defl(q,Gu)[0]
    ans=Counter()
    for fib in form_fibres(P,Gu,Sn,F,res,p,u0,('Q_x',)):
        assert fib[5].degree()==1 and fib[6:]==(1,1,1)
        ans[case(fib,M,D,p,u0,'Q_x')]+=1
    assert sum(ans.values())==2
    assert ans=={'excluded monic sixth':2}
    print('Q_h(x) contact census',dict(ans),flush=True)
    serialize()
