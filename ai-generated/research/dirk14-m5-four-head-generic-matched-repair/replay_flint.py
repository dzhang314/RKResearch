#!/usr/bin/env python3
"""Second, independent elimination backend: FLINT resultant and explicit residue fields."""
from itertools import combinations
from math import factorial, prod
from flint import fmpz_mod_mpoly_ctx, fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx
from replay import setup, tables, ROOTS, G


def forms(A,S,B,rho,Q,p5,a,b):
    m=[0]+[factorial(j)*A**(j-1)*prod(1-k*S for k in range(j+1,6)) for j in range(1,6)]
    clean={r:sum(m[j]*rho[r][j] for j in range(1,6)) for r in (a,b)}
    f=sum((p5[j]*factorial(j)*B.inv(720)%B.p)*A**(j-1)
          *prod(1-k*S for k in range(j+1,7)) for j in range(1,7))
    qt=[sum(m[j]*q[j] for j in range(1,6)) for q in Q]
    va=clean[a]*(a**3*(a-2*b)%B.p)
    vb=clean[b]*(b**3*(2*a-b)%B.p)
    n=b*va+a*vb
    d=va+vb
    h=sum(qt[j]*n**j*d**(5-j) for j in range(6))
    return f,h,qt,n,d


def det(M):
    # fq_default(0) is truthy in python-flint 0.9; use exact zero tests.
    M=[list(row) for row in M]
    r=M[0][0]*0+1
    for j in range(len(M)):
        i=next((i for i in range(j,len(M)) if not M[i][j].is_zero()),None)
        if i is None:return r*0
        if i!=j:M[i],M[j]=M[j],M[i];r=-r
        q=M[j][j]
        r=r*q
        for i in range(j+1,len(M)):
            a=M[i][j]/q
            for k in range(j+1,len(M)):M[i][k]=M[i][k]-a*M[j][k]
    return r


def check_forward(B,F,tau,Qy,z,next_choices):
    x=F([0,1])
    P,rem=divmod(F(Qy).compose(1-x),x-tau)
    assert rem.is_zero() and P.degree()==4
    alpha=1-z
    H8=F(B.add(B.leg(6),B.leg(7)))
    H9=F(B.add(B.leg(5),B.leg(6)))
    h8=H8(alpha)
    assert not h8.is_zero()
    HH=h8*H9-H9(alpha)*H8
    g=F(list(G))
    rems=[f%P for f in (HH,g,x*g,x*x*g)]
    assert not det([[f[j] for f in rems] for j in range(4)]).is_zero()
    def J(f):return F([0]+[f[j]/(j+1) for j in range(f.degree()+1)])
    M=J(x*(x-alpha)*(x-tau)*P)
    for e in next_choices:
        zz=1-e
        assert not (h8*M(zz)-M(alpha)*H8(zz)).is_zero()


def run(p):
    B,R,g=setup(p)
    C=fmpz_mod_poly_ctx(p)
    U=fmpz_mod_mpoly_ctx.get(("A","S"),p,"lex")
    A,S=U.gens()
    lim=prod(C([-pow(j,-1,p),1])**(6*(j-1)) for j in range(2,6))
    lead=1;total=0;pairs=0
    for z in R:
        X,p5,rho,Q=tables(B,R,g,z)
        for a,b in combinations(X,2):
            f,h,*_=forms(A,S,B,rho,Q,p5,a,b)
            raw=f.resultant(h,0)
            a103=[0]*104
            assert raw.degrees()==(0,103)
            for (i,j),c in raw.to_dict().items():
                assert i==0
                a103[j]=int(c)
            r,rem=divmod(C(a103),lim)
            assert rem.is_zero() and r.degree()==43 and r.is_squarefree()
            lead=lead*int(r.leading_coefficient())%p
            fac=r.factor()[1]
            assert sum(k.degree()*m for k,m in fac)==43
            for pol,e in fac:
                assert e==1 and pol.is_irreducible()
                K=fq_default_ctx(modulus=pol.monic(),var="s")
                F=fq_default_poly_ctx(K)
                ss=K.gen()
                f,h,qs,n,d=forms(F([0,1]),ss,B,rho,Q,p5,a,b)
                gg=f.gcd(h)
                assert gg.degree()==1
                aval=-gg[0]/gg[1]
                assert f(aval).is_zero() and h(aval).is_zero()
                dv=d(aval)
                assert not dv.is_zero()
                tau=1-n(aval)/dv
                check_forward(B,F,tau,[q(aval) for q in qs],z,[s for s in X if s not in (a,b)])
                total+=pol.degree()
            pairs+=1
    assert (pairs,total,lead)==(60,2580,{202751:54751,202987:129625}[p])
    print(p,"factor-by-factor independent FLINT roots",total,"leading product",lead,flush=True)


if __name__=="__main__":
    for p in ROOTS:
        run(p)
