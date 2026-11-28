"""Exact arithmetic-front and actual silent-eighth affine-coprime quintic closure."""
from field_gamma import *
from fifth_geometry import fifth_from_arith
from residue_tools import factors,read,extend
from flint import fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx,nmod_mpoly_ctx
from itertools import combinations
from collections import Counter,defaultdict
from pathlib import Path
def mod3(A,K,t0,u0,p):
    Z=defaultdict(int)
    for (i,j,k,r,s),v in A.to_dict().items():
        Z[r,s,k]+=mod(v,p)*pow(t0,i,p)*pow(u0,j,p)
    return K.from_dict({e:a%p for e,a in Z.items() if a%p})
def gamma(A,p):
    assert A.degrees()[:2]==(0,0)
    d=A.to_dict()
    return nmod_poly([int(d.get((0,0,i),0)) for i in range(A.degrees()[2]+1)],p)
def tail_poly():
    R,co,tc,sc,gs=model('arithmetic')
    A,B,a,b,ha,hb,m,Delta,H4,x,c,k,la,lb=gs
    H=quot_any(R,red(g**4*la*lb*(x-a)*(x-b)*(c-a)*(c-b)))
    assert H and H.degrees()[2]==19
    return H
def gamma_read(A,K,W,ga):
    v=[K(0)]*(A.degrees()[0]+1)
    for (i,j,k),q in A.to_dict().items():
        assert not j
        v[i]+=int(q)*ga**k
    return W(v)
def py(A,L,U,t0,u0,g0,r0,s0):
    vv=[L(0)]*(A.degrees()[5]+1)
    p=L.characteristic()
    TP=[L(1),t0];UP=[L(1),u0,u0*u0]
    G=[g0**i for i in range(A.degrees()[2]+1)]
    R=[r0**i for i in range(A.degrees()[3]+1)]
    S=[s0**i for i in range(A.degrees()[4]+1)]
    for (i,j,k,m,n,h),x in A.to_dict().items():
        vv[h]+=mod(x,p)*TP[i]*UP[j]*G[k]*R[m]*S[n]
    return U(vv)
def pre_rows(d):
    H,L,T,*_=d
    H3,L4=coeff(H,4,3),coeff(L,4,4)
    assert H3.degrees()[3]==L4.degrees()[3]==2
    W=red(coeff(H3,3,2)*L4-coeff(L4,3,2)*H3)
    assert W.degrees()[3]==1
    W0,W1=[coeff(W,3,i) for i in (0,1)]
    parents=[]
    for P in (H3,L4,T):
        n=P.degrees()[3]
        X=red(sum(coeff(P,3,i)*(-W0)**i*W1**(n-i) for i in range(n+1)))
        parents.append(tofield(X))
    return (H3,L4,W0,W1),parents

def local(data,fs,Tail,A9,Qp,p,tt,uu):
    H,L,T,F0,K,Hraw,Lraw,D0,*rest=data
    C0,X0,V,Delta,la,lb,a,b,x,c,k,R=rest[:12]
    H3,L4,W0,W1=pre_rows(data)[0]
    E0=model('arithmetic')[2][1]
    ctx=nmod_mpoly_ctx.get(('r','s','g'),p)
    HH,LL=[mod3(P,ctx,tt,uu,p) for P in (H,L)]
    wn=HH.resultant(LL,1)
    assert wn.degrees()==(14,0,103)
    for label,dp in [('tail19',Tail),('leading9',A9),('regular284',Qp)]:
        assert dp.degree() in (19,9,284)
        stat=Counter()
        for f,e in factors(dp):
            KK=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,f.coeffs()))),var='g')
            WW=fq_default_poly_ctx(KK)
            G=KK.gen()
            z=WW.gen()
            pre=lambda A:read(A,KK,WW,KK(tt),KK(uu),G,KK(0),3)
            T0=pre(T)
            assert T0.degree()==3
            aa,bb,xx,cc=[pre(A)[0] for A in (a,b,x,c)]
            assert all(m!=n for m,n in combinations((aa,bb,xx,cc),2))
            assert G!=0 and pre(la)[0]!=0 and pre(lb)[0]!=0
            if label=='tail19':
                c0=pre(C0);assert c0.degree()==1
                rho=-c0[0]/c0[1]
                assert all(rho!=v for v in (aa,bb,xx,cc))
                assert pre(E0)(rho)==pre(X0)(rho)==0
                bad=(z-rho)**2
            elif label=='leading9':
                d=pre(W1)[0]
                assert d!=0
                rho=-pre(W0)[0]/d
                assert pre(H3)(rho)==pre(L4)(rho)==T0(rho)==0
                bad=z-rho
            else:
                bad=WW(1)
            T1,rm=divmod(T0,bad)
            assert not rm and T1.degree()==3-bad.degree()
            q=T1.gcd(gamma_read(wn,KK,WW,G))
            if q==1:
                stat['no pole']+=1
                continue
            assert q.degree()>0
            for rfactor,fm in factors(q):
                K1,W1p,ip,r1=extend(KK,WW,rfactor)
                g1=ip(G)
                q1,l1=[read(A,K1,W1p,K1(tt),K1(uu),g1,r1,4) for A in (H,L)]
                assert q1.degree()==3 or l1.degree()==4
                dd=q1.gcd(l1)
                if dd==1:
                    stat['no fourth']+=1
                    continue
                assert dd.degree()>0
                for s_factor,sm in factors(dd):
                    K2,W2,jp,s2=extend(K1,W1p,s_factor)
                    cte=K2(tt),K2(uu),jp(g1),jp(r1),s2
                    yy=[py(A,K2,W2,*cte) for A in fs]
                    assert any(y.degree()==P.degrees()[5] for y,P in zip(yy,fs))
                    w=yy[0]
                    for y0 in yy[1:]:w=w.gcd(y0)
                    assert w==1
                    stat['no fifth']+=1
        want={'tail19':{279:{'no pole':3},752:{'no pole':5}},
              'leading9':{279:{'no pole':4},752:{'no pole':5}},
              'regular284':{279:{'no fifth':25},752:{'no fifth':30}}}
        assert stat==Counter(want[label][tt])
        print('t=',tt,label,'full gamma factors' ,[(a.degree(),m) for a,m in factors(dp)],
              '; strict physical fiber totals',dict(stat),flush=True)
    return True

def norm_diagonal(data,A):
    H,L,T,*_=data
    gs=data[8:20]
    C0,X0,V,Delta,la,lb,a,b,x,c,k,R=gs
    assert [f.degrees()[2:] for f in (H,L,T)]==[(13,2,3),(17,2,4),(29,3,0)]
    for P,d in [(H,13),(L,17),(T,29)]:
        assert all(j+k<=d for _,_,j,k,_ in P.to_dict())
    N,lc,den=exact((H,L,T))
    assert N.degrees()==(1,2,1401) and lc.degrees()==(1,2,26)
    assert all(v%1031 for v in den)
    Tail=monic(tofield(tail_poly()))
    X0=monic(tofield(red((x-a)*(x-b)*(c-a)*(c-b))))
    D=mul(mul(gf**22,power(X0,14)),mul(power(Tail,14),power(A,5)))
    assert Tail.degrees()[2]==19 and D.degrees()[2]==389
    q0=mm(liftf(N),mul(power(monic(liftf(lc)),28),D),logs=True)
    assert q0 is not None and q0.degrees()[2]==284
    print('exact degree673 with v^2=2: gamma^22 * four gaps^14 * tail19^14 * leading9^5 * cofactor284',flush=True)
    rows,ps=pre_rows(data)
    assert all(mm(P,A) is not None for P in ps)
    print('verified exact source H3, L4 and terminal at homogeneous -W0/W1 modulo A9',flush=True)
    return Tail,D,q0,rows[-1]

def mod_monic(A,p):
    return A*pow(int(A.leading_coefficient()),-1,p)

def test():
    st=monotonic();p=1031;u0=316
    assert fmpz(p).is_prime()
    assert P([-2,0,1]).factor()[1]==[(P([-2,0,1]),1)]
    assert P([2,-1,-4,1]).factor()[1]==[(P([2,-1,-4,1]),1)]
    assert (u0**3-4*u0*u0-u0+2)%p==0 and (3*u0*u0-8*u0-1)%p!=0
    R,(F0,K,H,L,D0,gs,fs)=arith()
    data=(*R,F0,K,H,L,D0,*gs,*fs)
    pa=Path(__file__).resolve().with_name('leading9_arith.txt')
    co={}
    for rr in pa.read_text().splitlines():
        v,u,g,c=rr.split()
        co[int(v),int(u),int(g)]=Q(c)
    A=F.from_dict(co)
    assert A.degrees()[2]==9 and monic(A)==A
    Tail,Guard,Q284,W1=norm_diagonal(data,A)
    fifth=fifth_from_arith(data)
    for t0 in (279,752):
        v0=2*t0%p
        assert (v0*v0-2)%p==0 and 2*v0%p!=0
        NK=nmod_mpoly_ctx.get(('r','s','g'),p)
        h,l,e=[mod3(P,NK,t0,u0,p) for P in R]
        assert [P.degrees() for P in (h,l,e)]==[(2,3,13),(2,4,17),(3,0,29)]
        outer=gamma(h.resultant(l,1).resultant(e,0),p)
        a0,t1,q0,d0=[fp(P,p,t0,u0) for P in (A,Tail,Q284,Guard)]
        assert outer.degree()==673 and [A0.degree() for A0 in (a0,t1,q0,d0)]==[9,19,284,389]
        assert mod_monic(d0*q0,p)==mod_monic(outer,p)
        assert a0.gcd(fp(tofield(W1),p,t0,u0))==1
        assert local(data,fifth,t1,a0,q0,p,t0,u0)
    print(f'Complete actual arithmetic-front affine-coprime genuine quintic silent eighth excluded ({monotonic()-st:.3f}s).')
if __name__=='__main__':test()
