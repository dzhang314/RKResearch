from fifth_mixed import *
from mixed_branches import read_outer
from reg_mod import at_place,sp,uni
from field_gamma import fp
from residue_tools import fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx,extend,mod,factors,read
from collections import Counter,defaultdict
from flint import nmod_mpoly_ctx,nmod_poly

def read_y(A,F,P,t0,u0,g,r,s):
    v=[F(0)]*(A.degrees()[5]+1)
    t0,u0=F(t0),F(u0)
    p=F.characteristic()
    tp=(F(1),t0);up=(F(1),u0,u0*u0)
    gp=[g**i for i in range(A.degrees()[2]+1)]
    rp=[r**i for i in range(A.degrees()[3]+1)]
    sp=[s**i for i in range(A.degrees()[4]+1)]
    for (i,j,k,l,m,n),x in A.to_dict().items():
        v[n]+=mod(x,p)*tp[i]*up[j]*gp[k]*rp[l]*sp[m]
    return P(v)

def check(front,p,tt,uu,exactQ):
    RR,VV,Proj,X=at_place(front,p,tt,uu)
    ch=fp(exactQ,p,tt,uu)
    assert ch.degree()==270
    ch=ch.gcd(Proj[1]).gcd(Proj[2])
    assert ch.degree()==198
    print(front,tt,'true corrected projected regular gamma factors',[(f.degree(),e) for f,e in factors(ch)],flush=True)
    inner=VV[1].resultant(VV[2],1)
    W,H,O,K=RR
    fs=fifth(front)
    v=Counter()
    for f,e in factors(ch):
        F=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,f.coeffs()))),var='g')
        P=fq_default_poly_ctx(F);G=F.gen()
        read_r=lambda A:read(A,F,P,F(tt),F(uu),G,F(0),3)
        W0=read_r(W)
        inn=read_outer(inner,F,P,G)
        assert W0.degree()==3
        t= W0.gcd(inn)
        if t.degree()==0:
            v['theta empty',f.degree()]+=1
            continue
        assert t
        for r0,er in factors(t):
            K0,W1,ip,u1=extend(F,P,r0)
            g1=ip(G)
            read_s=lambda A:read(A,K0,W1,K0(tt),K0(uu),g1,u1,4)
            a,b,c=map(read_s,(H,O,K))
            assert a.degree()==3 or b.degree()==4 or c.degree()==4
            s=a.gcd(b).gcd(c)
            if s.degree()==0:
                v['s empty',f.degree(),r0.degree()]+=1
                continue
            assert s
            for w,es in factors(s):
                K1,W2,iq,x=extend(K0,W1,w)
                g2,r2=iq(g1),iq(u1)
                rs=[read_y(f0,K1,W2,tt,uu,g2,r2,x) for f0 in fs]
                dims=tuple(q.degree() for q in rs)
                assert any(q.degree()==P.degrees()[5] for q,P in zip(rs,fs))
                y=rs[0]
                for b0 in rs[1:]:y=y.gcd(b0)
                assert y==1
                v['y gcd',f.degree(),r0.degree(),w.degree(),y.degree()]+=1
    print(front,tt,'actual physical fifth completion',v,flush=True)
    return v
