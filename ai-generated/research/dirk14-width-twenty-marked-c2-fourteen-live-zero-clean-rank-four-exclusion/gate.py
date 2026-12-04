"""Exact other-three dirty-clock arithmetic for the zero-clean repeated pair."""
from sys import argv
from math import comb
from flint import nmod_poly, fq_default_ctx, fq_default_poly_ctx, fmpz_mod_poly_ctx
mode=argv[1]

L=[(-1)**(7-i)*comb(7,i)*comb(7+i,i) for i in range(8)]
D=[(i+1)*L[i+1] for i in range(7)]
C=[179,-2211,10230,-21023,16200]
for p in (1237,1361):
    Dp=nmod_poly(D,p)
    roots=Dp.roots()
    assert Dp.degree()==6 and len(roots)==6 and all(m==1 and int(z) not in (0,1) for z,m in roots)
    counts=[]
    for which,q in ((0,[-2,7]),(1,C)):
        S0=nmod_poly(q,p); assert S0.degree()==len(q)-1
        total=0
        for tpoly,mult in S0.factor()[1]:
            assert mult==1
            F=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)([int(z) for z in tpoly.coeffs()]),
                             fq_type="FQ_NMOD")
            P=fq_default_poly_ctx(F); X=P.gen(); t=F.gen()
            assert t*(2*t-1)*(3*t-1)*(4*t-1)*(16*t-5)
            vv=X**3-X**2+t*X-t*t/(9*(1-2*t))
            F0=P([vv[j]/(j+2) for j in range(4)])
            d=t/(12*t-3)
            z=d if which==0 else t*(22*t-7)/(15*(4*t-1)*(3*t-1))
            assert z
            if which:
                old,rem=divmod(vv,X-z)
                assert not rem
                compare=old*(X-d)
            else:
                compare=vv
            assert compare.degree()==3 and compare.gcd(compare.derivative()).degree()==0
            normx=X*X*F0
            for rr,_ in roots:
                R=F(int(rr)); scale=R/z
                pq,rem=divmod(Dp,nmod_poly([-int(rr),1],p))
                assert not rem and pq.degree()==5
                H=X*scale*P([F(int(pq[j]))*scale**j for j in range(6)])
                if mode=="fast":
                    a,b,c=[f%compare for f in (normx,X*normx,H)]
                    det=(a[0]*(b[1]*c[2]-b[2]*c[1])
                         -a[1]*(b[0]*c[2]-b[2]*c[0])
                         +a[2]*(b[0]*c[1]-b[1]*c[0]))
                    assert det
                else:
                    inv=normx.inverse_mod(compare)
                    assert (H*inv%compare).degree()==2
                total+=tpoly.degree()
        counts.append(total)
    assert counts==[6,24]
    print(p,"other-three affine exclusions",*counts)
print("Both zero-clean rank-four repeated clock shapes excluded.")
