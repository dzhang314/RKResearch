"""Variable forward horizon: exact original two linear ratios and matched fifth test."""
import source
from nodal import algebra
from sympy.polys.fields import field
from sympy.polys.rings import ring
from math import prod
import sympy as s

def scalar(sign=1):
    R,l,h,pol,D,N,G=algebra(sign)
    E=R.domain
    k=R(E.from_sympy(sign*s.sqrt(3)))
    nu=2*k/3
    y=[(1+l)*h,l*(1+l)*h,l*h,nu*l*h]
    C=[(1-v)*n for v,n in zip(y,N,strict=True)]
    R1,R2=2*l+1,52*(2*l+1)*(5*l*l+12*l+5)
    L1,L2=(1+l)**3,3*(4+k)*(1+l)**3*(13*l*l+(23+4*k)*l+13)
    J1=L1*C[1]-R1*C[2]
    J2=L2*C[1]-R2*C[3]
    B1=L1*y[1]*C[1]-R1*y[2]*C[2]
    B2=L2*y[1]*C[1]-R2*y[3]*C[3]
    assert B1-y[2]*J1==L1*C[1]*(y[1]-y[2])
    assert B2-y[3]*J2==L2*C[1]*(y[1]-y[3])
    assert J1/2-B1==pol[1] and J2/2-B2==pol[2]
    J=J2*B1-J1*B2
    return R,l,h,k,y,pol[0],D,N,J1,B1,J2,B2,J

def first5(sign=1):
    K0=s.QQ.algebraic_field(s.sqrt(3))
    K,l=field('ell',K0)
    R,Y=ring('Y',K)
    k=K(K0.from_sympy(sign*s.sqrt(3)))
    t=l/(l+1); w=2*k*t/3
    r=(2*l+1)/(1+l)**3
    c=-l*l*(l+2)/(2*l+1)
    q=40*(l+K(1)/2)*(l*l+12*l/5+1)/(3*(4+k)*(l+1)**3*(l*l+(23+4*k)*l/13+1))
    y=[l,t,w,K(1)]
    val=[-c,-c*r,-c*q,K(1)]
    m=R.zero
    for i,u in enumerate(y):
        m+=R(val[i])*prod((Y-v)*R(K.one/(u-v)) for j,v in enumerate(y) if j!=i)
    f=Y*m
    assert all(not (f.evaluate(Y,u)-a*u).numer for u,a in zip(y,val,strict=True))
    def I(x):
        return sum(a*x**(j+1)/(j+1)for (j,),a in f.items())
    ci=I(K.one)
    assert ci
    return K,l,k,f,ci,I

def matched_quotient():
    from flint import nmod_mpoly_ctx,nmod_poly,nmod_mat
    R,l,h,k,y,F,D,N,J1,B1,J2,B2,J=scalar()
    K,L,k,f,m,I=first5()
    M=m.numer.monic()
    p=1000000007
    C=nmod_mpoly_ctx.get(('ell','h'),p)
    for c in (82062379,917937628):
        assert s.isprime(p) and c*c%p==3
        def cf(v):
            a=0
            for b in v.to_list():
                b=s.Rational(b)
                assert int(b.q)%p
                a=(a*c+int(b.p)*pow(int(b.q),-1,p))%p
            return a
        def mp(f):
            return C.from_dict({e:cf(v) for e,v in f.items()})
        ff,jj=map(mp,[F,J])
        assert ff.degrees()[1]==F.degrees()[1]==16
        assert jj.degrees()[1]==J.degrees()[1]==27
        es=nmod_poly([cf(M.get((i,),K.domain.zero))for i in range(4)],p)
        assert es.degree()==3 and int(es[3])==1
        rr=ff.resultant(jj,1)
        data=rr.to_dict()
        assert all(j==0 for _,j in data)
        P=nmod_poly([data.get((i,0),0) for i in range(rr.degrees()[0]+1)],p)
        assert P.gcd(es).degree()==0
        rem=P%es
        columns=[]
        X=nmod_poly([0,1],p)
        for i in range(3):
            columns.append([int(rem[j])for j in range(3)])
            rem=rem*X%es
        dd=int(nmod_mat([[columns[j][i]for j in range(3)]for i in range(3)],p).det())
        assert dd
        print('split root',c,'preserved h-degrees',ff.degrees()[1],jj.degrees()[1],
              'modular ell resultant degree',P.degree(),'matched quotient determinant',dd)

if __name__=='__main__':
    for sign in (1,-1):
        R,l,h,k,y,F,D,N,J1,B1,J2,B2,J=scalar(sign)
        print('sign',sign,'signed bidegrees F,slope1,rhs1,slope2,rhs2,horizon-eliminant',
              [g.degrees() for g in [F,J1,B1,J2,B2,J]])
        K,l,k,f,m,I=first5(sign)
        print('actual matched fifth primitive degrees',m.numer.degree(l.numer.ring.gens[0]),
              m.denom.degree(l.numer.ring.gens[0]))
        r=m.numer.monic(); d=m.denom.monic()
        l0=l.numer.ring.gens[0]
        k0=k.numer[(0,)]
        assert r==l0**3+((204+39*k0)/115)*l0**2+((142+17*k0)/115)*l0+(39-k0)/115
        assert d==(l0+K.domain(1)/2)*(l0*l0+((23+4*k0)/13)*l0+1)
        print('matched fifth numerator monic coefficients high-to-low:',[K.domain.to_sympy(r[(j,)]) for j in range(3,-1,-1)])
        print('matched fifth denominator monic coefficients high-to-low:',[K.domain.to_sympy(d[(j,)]) for j in range(3,-1,-1)])
    matched_quotient()
