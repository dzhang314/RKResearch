"""Regular arithmetic actual hole seven and actual silent eight, complete exact proof."""
from first5_model import model
from first5_projection import project,mod2
from rear_poly import rear
from head_partition import partition
from silent_checks import signed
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
    L,Z,lm,zm=partition()
    S,A,C=project()
    B,den,num,hc,F=rear()
    q,rows,gs=model()
    assert (2*T0*T0-1)%P==0 and 4*T0%P!=0
    ctx=nmod_mpoly_ctx.get(('r','gamma','s','y'),P,ordering='lex')
    md=lambda q:mod2(q,P,T0,ctx)
    S0,B0,Am,Q4=map(md,(S,B,A,q))
    Q5,F5,AA,TT=map(md,rows)
    DL,na,nb,D,Lr,Hr,J,RA,RT=map(md,gs)
    den,num,F=map(md,(den,num,F))
    hs=tuple(map(md,hc))
    Gm=md(C)
    gam=ctx.gens()[1]
    assert Q4.resultant(Am,2)==Gm==S0*gam**19*na**3*nb**4
    assert Q5.resultant(F5,3)==Am*gam**2
    lf,zf=map(factors,(lm,zm))
    assert sorted((u.degree(),e) for u,e in lf)==[(1,1),(2,1)]
    assert sorted((f.degree(),e) for f,e in zf)==[
        (1,1),(2,1),(2,1),(2,1),(2,1),(2,1),(4,1),(4,1),(6,1),(7,1),
        (10,1),(12,1),(14,1),(16,1),(30,1),(30,1),(34,1),(35,1),(47,1),
        (55,1),(154,1),(821,1)]
    h=(S0,B0,Am,Q4,Q5,F5,AA,TT,DL,na,nb,D,Lr,Hr,J,RA,RT,den,num,F,*hs)
    seen=Counter()
    for lost,f in [(True,q) for q,_ in lf]+[(False,q) for q,_ in zf]:
        K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(P)([int(x) for x in f.coeffs()]),var='g')
        W=fq_default_poly_ctx(K)
        ga=K.gen()
        gp=[ga**i for i in range(max(q.degrees()[1] for q in h)+1)]
        def getr(A):
            v=[K(0)]*(A.degrees()[0]+1)
            for (i,j,k,l),q in A.to_dict().items():
                assert k==l==0
                v[i]+=int(q)*gp[j]
            return W(v)
        r0,s0=map(getr,(S0,B0))
        t0=r0.gcd(s0)
        if lost:
            assert [u.degree() for u in (r0,s0,t0)]==[29,14,0] and t0==1
            seen['exact r-leading loss',f.degree()]+=1
            continue
        assert [u.degree() for u in (r0,s0,t0)]==[30,15,1]
        rr=-t0[0]/t0[1]
        rp=[rr**i for i in range(max(q.degrees()[0] for q in h)+1)]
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
        sp=[ss**i for i in range(max(q.degrees()[2] for q in h)+1)]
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
        delta,a,b,ds,lr,hr,j,ra,rt,l,n=map(val,(DL,na,nb,D,Lr,Hr,J,RA,RT,den,num))
        assert all(v!=0 for v in (ga,delta,a,b,ds,lr,hr,l,n))
        gap=n/l
        tail=gety(F)
        assert tail.degree()==4 and tail(gap)==0
        c=1-ga-gap
        hh=[val(v)*ga**i for i,v in enumerate(hs)]
        t=K(T0); alpha0,beta0=2+2*t,3+4*t
        d01,tests=signed(K,W,ga,rr,alpha0,beta0,ss,y,t,ds,ra,rt,delta,b,hh,c)
        print('actual fifth field degree',f.degree(),'signed determinant zero?',d01==0,
              'literal sixth signed/terminal zero flags',[s==0 for s in tests],flush=True)
        assert d01!=0 and any(v!=0 for v in tests)
        seen['actual sixth and signed rear',f.degree()]+=1
    assert seen==Counter({('exact r-leading loss',1):1,('exact r-leading loss',2):1,
                          'no actual fifth':16,**{('actual sixth and signed rear',d):1
                                                  for d in (1,2,7,34,47,821)}})
    print('all complete fields: exact leading loss 2; no actual fifth 16; full affine actual sixth and signed contradiction 6',flush=True)

if __name__=='__main__':
    t=monotonic()
    check()
    print(f'Regular arithmetic actual seventh, actual silent eighth excluded ({monotonic()-t:.3f}s).')
