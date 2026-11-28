"""Corrected regular arithmetic actual hole seven, true ordinary arithmetic eighth."""
from first5_model import model,red,g
from first5_projection import project,divide,mod2
from arith_polys import tails,exact_projection
from exact_arithmetic import exact_gamma,as_gamma
from literal_sixth import literal_sixth
from flint import nmod_mpoly_ctx,fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx
from collections import Counter
from functools import reduce
from time import monotonic

P,T0=1009,285

def factors(Q):
    u,f=Q.factor()
    Z=Q**0*u
    for a,e in f:
        Z*=a**e
    assert Z==Q
    return f

def check():
    R,Rm=exact_gamma()
    S,A,C=project()
    B,_=exact_projection()
    U,Phi,hc=tails()
    q,rows,gs=model()
    assert (2*T0*T0-1)%P==0 and (4*T0)%P!=0
    ctx=nmod_mpoly_ctx.get(('r','gamma','s','y'),P,ordering='lex')
    md=lambda q:mod2(q,P,T0,ctx)

    nb0=gs[2]
    Z=divide(R,red(nb0**54))
    assert R.degrees()[2]==2339 and Z.degrees()[2]==2123
    assert red(red(nb0**54)*Z)==R
    nbm=as_gamma(md(nb0),P,4)
    zm=as_gamma(md(Z),P,2123)
    assert Rm.degree()==2339 and Rm[0]!=0
    assert nbm.degree()==4 and zm.degree()==2123 and zm[0]!=0
    assert Rm==nbm**54*zm and nbm.gcd(zm)==1
    assert sorted((p.degree(),e) for p,e in factors(nbm))==[(1,1),(3,1)]
    print('exact gamma= n_beta^54 (216-degree genuine guard) times full residual degree2123',flush=True)

    S0,B0,Am,Q4,Um,Phim=map(md,(S,B,A,q,U,Phi))
    Q5,F5,AA,TT=map(md,rows)
    DL,na,nb,D,Lr,Hr,J,RA,RT=map(md,gs)
    hs=tuple(map(md,hc))
    Gm=md(C)
    gam=ctx.gens()[1]
    assert Q4.resultant(Am,2)==Gm==S0*gam**19*na**3*nb**4
    assert Q5.resultant(F5,3)==Am*gam**2
    assert Um.degrees()[3]==3 and Phim.degrees()[3]==5
    assert Um.resultant(Phim,3)==B0*gam**2
    zf=factors(zm)
    wanted=[1,1,6,6,6,8,10,17,22,40,44,52,54,56,78,131,156,1435]
    assert sorted((f.degree(),e) for f,e in zf)==[(j,1) for j in wanted]
    print('complete full gamma residue factors',wanted,flush=True)
    pool=(S0,B0,Am,Q4,Q5,F5,AA,TT,DL,na,nb,D,Lr,Hr,J,RA,RT,Um,Phim,*hs)
    seen=Counter()
    for f,e in zf:
        K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(P)([int(x) for x in f.coeffs()]),var='g')
        W=fq_default_poly_ctx(K)
        ga=K.gen()
        gp=[ga**i for i in range(max(q.degrees()[1] for q in pool)+1)]
        def getr(A):
            v=[K(0)]*(A.degrees()[0]+1)
            for (i,j,k,l),q in A.to_dict().items():
                assert k==l==0
                v[i]+=int(q)*gp[j]
            return W(v)
        r0,s0=map(getr,(S0,B0))
        t0=r0.gcd(s0)
        assert [u.degree() for u in (r0,s0,t0)]==[30,24,1]
        rr=-t0[0]/t0[1]
        rp=[rr**i for i in range(max(q.degrees()[0] for q in pool)+1)]
        def gets(A):
            v=[K(0)]*(A.degrees()[2]+1)
            for (i,j,k,l),q in A.to_dict().items():
                assert l==0
                v[k]+=int(q)*rp[i]*gp[j]
            return W(v)
        hw=list(map(gets,(Q4,Am)))
        s1=hw[0].gcd(hw[1])
        assert [v.degree() for v in (*hw,s1)]==[2,9,1]
        ss=-s1[0]/s1[1]
        sp=[ss**i for i in range(max(q.degrees()[2] for q in pool)+1)]
        def gety(A):
            v=[K(0)]*(A.degrees()[3]+1)
            for (i,j,k,l),q in A.to_dict().items():
                v[l]+=int(q)*rp[i]*gp[j]*sp[k]
            return W(v)
        yy=list(map(gety,(Q5,F5,AA,TT)))
        Y=reduce(lambda a,b:a.gcd(b),yy)
        assert [v.degree() for v in yy]==[2,2,2,2]
        if Y.degree()==0:
            assert Y==1
            seen['no actual fifth']+=1
            continue
        assert Y.degree()==1
        y=-Y[0]/Y[1]
        val=lambda q:gety(q)(y)
        delta,a,b,ds,lr,hr,j,ra,rt=map(val,(DL,na,nb,D,Lr,Hr,J,RA,RT))
        assert all(v!=0 for v in (ga,delta,a,b,ds,lr,hr))
        hh=[val(v)*ga**i for i,v in enumerate(hs)]
        t=K(T0); alpha0,beta0=2+2*t,3+4*t
        v=literal_sixth(K,W,ga,rr,alpha0,beta0,ss,y,t,ds,ra,rt,delta,b,hh)
        u,p=map(gety,(Um,Phim))
        assert [w.degree() for w in (u,p)]==[3,5]
        gd=arith_rear(K,W,ga,rr,alpha0,beta0,ss,y,v,b,hh,u,p)
        print('actual fifth field degree',f.degree(),'true primitive/rear gap gcd degree',gd,
              '; all paid signed/terminal gcd 1',flush=True)
        seen['actual sixth and signed rear',f.degree()]+=1
    assert seen==Counter({'no actual fifth':13,**{('actual sixth and signed rear',d):1
                                                  for d in (6,17,22,40,1435)}})
    print('all complete fields: no actual fifth 13; full affine actual sixth and signed arithmetic contradiction 5',flush=True)

def arith_rear(K,W,g,r,a,b,s,y,v,nb,hh,primitive,phi):
    X=W.gen(); z=K(0)
    H=W([hh[j]/g**j for j in range(5)])
    A=H(r)
    assert phi[5]==-8*g**4*H[4]!=0
    def I(P,j=0):
        return sum((P[i]/(i+j+1) for i in range(P.degree()+1)),z)
    B=I(H)
    assert A!=0 and B==nb and B!=0
    def J(P,j=0):
        return A*I(P,j)-B*r**j*P(r)
    assert all(J(H,j)==0 for j in range(4))
    x=1-g
    N5=W(1)
    for peg in (a,b,s,y,v):
        N5*=X-g*peg
    E=N5*(X-x)
    j0,j1,j2,j3=[J(E,i) for i in range(4)]
    m4,m5=J(H,4),J(H,5)
    c,d,k=x-g*X,x-2*g*X,1+2*X-X*X
    h3,h4=H[3],H[4]
    d0=j2-(c+d)*j1+c*d*j0
    d1=j3-(c+d)*j2+c*d*j1
    Q=m4-h4*d0
    T=(E[5]-c-d)*m4+m5-h3*d0-h4*d1
    terminal=k*N5(c)+2*N5(x)
    assert [v.degree() for v in (Q,T,terminal)]==[2,2,7]
    D=primitive.gcd(phi)
    assert reduce(lambda a,b:a.gcd(b),(D,Q,T,terminal))==1
    return D.degree()

if __name__=='__main__':
    t=monotonic()
    check()
    print(f'Regular arithmetic actual seventh, genuine ordinary arithmetic eighth excluded ({monotonic()-t:.3f}s).')
