"""Exact early-anchor rank loss exclusion for corrected actual ordinary hole seven."""
from exact5 import exact_base, exact_s
from rank5_model import coeff
from sixth_rears import fiber
from flint import fmpz, nmod_poly, fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx
from collections import Counter
from time import monotonic

PRIME = 1013


def factors(P):
    u,fac=P.factor()
    q=(P**0)*u
    for f,e in fac:
        q*=f**e
    assert q==P
    return fac


def mod(x):return int(x.p)*pow(int(x.q),-1,PRIME)%PRIME


def upoly(x):return nmod_poly([mod(t) for t in x.coeffs()],PRIME)


def extend(K,W,P):
    m=P.degree()
    if m==1:
        return K,W,lambda a:a,-P[0]/P[1]
    n=K.degree()
    p=K.characteristic()
    # An irreducible factor of degree m over K splits in this field.
    # One relative root suffices: the others are conjugate over K.
    B=fmpz_mod_poly_ctx(p).random_element(degree=n*m,monic=True,irreducible=True)
    E=fq_default_ctx(modulus=B,var='w')
    U=fq_default_poly_ctx(E)
    KB=U([int(x) for x in K.modulus().coeffs()])
    roots=KB.roots(multiplicities=False)
    assert len(roots)==n
    z=roots[0]
    def inject(a):
        return U([int(x) for x in a.to_list()])(z)
    assert inject(K.gen())==z and KB(z)==0
    Q=U([inject(a) for a in P.coeffs()])
    rt=Q.roots(multiplicities=False)
    assert len(rt)==m and all(Q(q)==0 for q in rt)
    return E,U,inject,rt[0]


def read(E,U,A,idx,*fixed):
    aa=[E(0)]*(A.degrees()[idx]+1)
    for e,q in A.to_dict().items():
        v=E(mod(q))
        for j,k in enumerate(e):
            if j!=idx:
                v*=fixed[j]**k
        aa[e[idx]]+=v
    return U(aa)


def check():
    assert fmpz(PRIME).is_prime()
    M,R,lc,rc,red,rows,guards,params,Vabs=exact_base()
    Z,H,linear,S=exact_s()
    base_factors=factors(upoly(Vabs))
    assert sorted((f.degree(),j) for f,j in base_factors)==[(2,1)]*3+[(18,1)]
    assert upoly(Vabs).degree()==24 and upoly(M).degree()==8
    count=Counter()
    for f,_ in base_factors:
        K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(PRIME)([int(x) for x in f.coeffs()]),var='rho')
        W=fq_default_poly_ctx(K)
        rho=K.gen()
        zero=K(0)
        assert rho!=0
        gm= W([mod(v) for v in M.coeffs()])
        grho=read(K,W,R,1,rho,zero,zero,zero)
        gf=grho.gcd(gm)
        assert gm.degree()==8 and gf.degree()==1
        gamma=-gf[0]/gf[1]
        assert gamma!=0
        reads=lambda A: read(K,W,A,2,rho,gamma,zero,zero)
        assert reads(lc)[0]!=0 and reads(rc)[0]!=0
        assert read(K,W,R,0,zero,gamma,zero,zero).degree()==3
        zp,hp,up,sp=map(reads,(Z,H,guards[2],S))
        assert [p.degree() for p in (zp,hp,up,sp)]==[3,1,2,6]
        assert sp==zp*hp*up and zp.gcd(hp*up)==1

        # H is the exact common quadratic-coefficient loss factor, not just
        # a residual coincidence. At actual H(s)=0 use the exact linear pair.
        sbad=-hp[0]/hp[1]
        assert hp[1]==1
        badp=[read(K,W,P,3,rho,gamma,sbad,zero) for P in linear]
        assert [p.degree() for p in badp]==[1,1] and badp[0].gcd(badp[1])==1
        count['double leading loss',f.degree(),1]+=1

        # Regular Z3 branch. No y root is omitted, and no guard inferred
        # from dropping a residue root of U (U was removed exactly).
        for sf,e in factors(zp):
            assert e==1
            E,U,inj,s=extend(K,W,sf)
            rh,ga=inj(rho),inj(gamma)
            z=E(0)
            read_y=lambda A:read(E,U,A,3,rh,ga,s,z)
            Ap,Tp=map(read_y,rows[:2]); yy=Ap.gcd(Tp)
            assert [p.degree() for p in (Ap,Tp,yy)]==[2,2,1]
            y=-yy[0]/yy[1]
            val=lambda A:read_y(A)(y)
            D,B,Hscale,pad,RA,RT,J,V=map(val,guards)
            a,b,ha,hb,La,Ka,t=map(val,params[0])
            assert all(v!=0 for v in (D,B,Hscale,pad,ha,hb,ga,J))
            assert 2*t*t==1 and ha==(a-1)/2 and hb==(b-1-(1+6*t)/2)/2
            hx=list(map(val,params[1]))
            hh=[hx[i]*ga**i for i in range(5)]
            assert hh[4]==-70*ga**4*ha*B!=0
            fiber(E,U,ga,ga*rh,a,b,s,y,t,D,RA,RT,Hscale,ha*D,hh)
            count['regular all rear cuts',f.degree(),sf.degree()]+=1
    assert count==Counter({('double leading loss',2,1):3,('double leading loss',18,1):1,
                            ('regular all rear cuts',2,1):1,('regular all rear cuts',2,2):1,
                            ('regular all rear cuts',2,3):2,('regular all rear cuts',18,1):1,
                            ('regular all rear cuts',18,2):1})
    print('absolute gamma/rho degrees 8/24 complete at',PRIME,';',dict(sorted(count.items())),flush=True)
    print('all four exact double leading-loss pairs full linear and gcd 1; all six regular fields full y quadratics,\n'
          'affine true sixth unit slope; ordinary star/arith and silent-eighth signed cuts all fail.',flush=True)

if __name__=='__main__':
    t=monotonic()
    check()
    print(f'Arithmetic-front actual seventh hole, early ab rank loss excluded ({monotonic()-t:.3f}s).')
