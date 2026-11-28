from structural_guess import *
from lost import uni as ufield,lost
from residue_tools import fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx,extend,read
from collections import Counter

def read_outer(N,K,W,z):
    v=[K(0)]*(N.degrees()[0]+1)
    for (i,j,k),q in N.to_dict().items():
        assert not j
        v[i]+=int(q)*z**k
    return W(v)

def cuts(front,p,t0,u0):
    R=ordinal(front)
    P9,B6,L7,Cp=candidates(front)
    A,B,ha,hb,a,b,c,x,d,k,H4=setup(front)[0]
    S,E2,U,sa,sb,sc,sx=setup(front)[1]
    alpha,beta,Z=setup(front)[2]
    CT=nmod_mpoly_ctx.get(('theta','s','g'),p)
    spc=lambda A:sp(A,CT,p,t0,u0)
    WW,H,L,K=map(spc,R)
    Hx=H.resultant(L,1)
    assert Hx.degrees()==(17,0,107)
    h0=ufield(L7,p,t0,u0)
    z0=ufield(P9,p,t0,u0)
    b0=ufield(B6,p,t0,u0)
    assert [h0.degree(),z0.degree(),b0.degree()]==[7,9,6]
    for name,root in [('L7',h0),('A9',z0),('B6',b0)]:
        res=Counter()
        for f,e in factors(root):
            assert e==1
            K0=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,f.coeffs()))),var='g')
            W0=fq_default_poly_ctx(K0);G=K0.gen();q=W0.gen()
            rd=lambda A:read(A,K0,W0,K0(t0),K0(u0),G,K0(0),3)
            if name=='A9':
                ts=rd(R[0])
                assert ts.degree()==2
            else:
                T0=rd(R[0])
                assert T0.degree()==3
                l0,l1=(rd(alpha),rd(Z)) if name=='L7' else (rd(sa),rd(sb))
                if l0.degree()==1:rho=-l0[0]/l0[1]
                else:
                    assert l1.degree()==1
                    rho=-l1[0]/l1[1]
                assert l0(rho)==l1(rho)==0
                assert rd(sc)(rho)!=0 and rd(sx)(rho)!=0 and rd(beta)(rho)==0
                D=(q-rho)**(2 if name=='L7' else 1)
                ts,rem=divmod(T0,D)
                assert not rem and ts.degree()==3-D.degree()
            Hr=read_outer(Hx,K0,W0,G)
            assert ts.gcd(Hr)==1
            res[f.degree()]+=1
        wanted={
            ('star',279,'A9'):[1,2,6],('star',752,'A9'):[1,2,6],
            ('star',279,'B6'):[1,1,2,2],('star',752,'B6'):[1,1,2,2],
            ('star',279,'L7'):[1,1,1,4],('star',752,'L7'):[1,1,1,4],
            ('arithmetic',279,'A9'):[1,1,2,5],('arithmetic',752,'A9'):[1,1,2,2,3],
            ('arithmetic',279,'B6'):[6],('arithmetic',752,'B6'):[1,2,3],
            ('arithmetic',279,'L7'):[1,2,4],('arithmetic',752,'L7'):[7],
        }[front,t0,name]
        assert res==Counter(wanted)
        print(front,t0,name,'all gamma degrees',wanted,'; remaining true terminal theta quotient and inner gcd one',flush=True)
