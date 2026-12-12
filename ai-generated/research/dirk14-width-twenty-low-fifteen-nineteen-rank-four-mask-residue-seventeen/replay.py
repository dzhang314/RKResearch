#!/usr/bin/env python3
"""Exact extension-field census for the rank-four fourth determinant."""
from collections import Counter
from hashlib import sha256
from itertools import permutations,product
from math import comb,isqrt,lcm,prod
import sys

from flint import fq_default_ctx,fq_default_poly_ctx,nmod_poly


def leg(n):
    return [(-1)**(n+j)*comb(n,j)*comb(n+j,j) for j in range(n+1)]


def jac(n):
    a,b=leg(n),leg(n+1)
    c=[u+v for u,v in zip(a+[0],b)]
    assert c[0]==0 and all(not u%2 for u in c)
    return [u//2 for u in c[1:]]


def census(p,weighted_zero,direct):
    assert p>13 and all(p%i for i in range(2,isqrt(p)+1))
    base=[jac(n) for n in (8,7,6,5)] if weighted_zero else [leg(n) for n in (8,7,6)]
    base=[a+[0]*(9-len(a)) for a in base]
    lead=pow(base[0][-1],-1,p)
    cache={}
    statistics=Counter()
    signature=sha256()
    ntry=0
    repeats=0
    zeros=0
    for pars in product(range(p),repeat=len(base)-1):
        h=[lead*(a+sum(t*b for t,b in zip(pars,bs)))%p for a,*bs in zip(*base)]
        assert h[-1]==1
        f=nmod_poly(h,p)
        ff=f.factor()[1]
        assert prod(g**e for g,e in ff)==f
        m=lcm(*(g.degree() for g,e in ff))
        if m not in cache:
            Fc=fq_default_ctx(p,m,"z",fq_type="FQ_NMOD")
            cache[m]=Fc,fq_default_poly_ctx(Fc)
        F,R=cache[m]
        poly=R(h)
        ff=poly.factor()[1]
        assert all(g.degree()==1 for g,e in ff)
        assert prod(g**e for g,e in ff)==poly
        roots=sorted((-g[0]/g[1] for g,e in ff),key=lambda r:tuple(r.to_list()))
        assert len({tuple(r.to_list()) for r in roots})==len(roots)
        repeats+=len(roots)<8
        zeros+=any(r==0 for r in roots)
        zero,one=F(0),F(1)

        def mul(f,g):
            out=[zero]*(len(f)+len(g)-1)
            for i,a in enumerate(f):
                for j,b in enumerate(g):
                    out[i+j]=out[i+j]+a*b
            return out

        def val(f,x):
            a=zero
            for b in reversed(f):
                a=a*x+b
            return a

        def prim(fs):
            return sum(a/F(j+1) for j,a in enumerate(fs))

        good=[]
        v=[]
        for r in roots:
            if r==0:
                continue
            if direct:
                q,rem=divmod(poly,R([-r,one]))
                assert rem.is_zero()
                fs=q.coeffs()
            else:
                fs=[zero]*8
                fs[-1]=one
                for j in range(6,-1,-1):
                    fs[j]=h[j+1]+r*fs[j+1]
                assert h[0]+r*fs[0]==0
            assert mul(fs,[-r,one])==poly.coeffs()
            I=prim([zero]+fs if weighted_zero else fs)
            if I!=0:
                good.append(r)
                v.append((r if weighted_zero else one)/I)
        assert len(good)>=4, (pars,"unit denominators")

        def herm(nodes,r):
            out=[]
            for a in nodes:
                other=(zero,)+tuple(x for x in nodes if x!=a)
                if direct:
                    f=[one]
                    for x in other:
                        w=one/(a-x)
                        f=mul(f,[-x*w,w])
                    der=lambda g:[j*u for j,u in enumerate(g) if j]
                    sl=val(der(f),a)
                    fs=mul(f,f)
                    J=mul(fs,[1+2*a*sl,-2*sl])
                    M=mul(fs,[a,-one])
                    out.append((val(der(J),r),val(J,r),val(der(M),r),val(M,r)))
                else:
                    c=prod((r-x)/(a-x) for x in other)
                    L=sum(one/(a-x) for x in other)
                    U=sum(one/(r-x) for x in other)
                    W=1-2*(r-a)*L
                    out.append((2*c*c*(U*W-L),c*c*W,-c*c*(1+2*(r-a)*U),-c*c*(r-a)))
            return tuple(zip(*out))

        dot=lambda a,b:sum(x*y for x,y in zip(a,b))
        for i,j,k,l in permutations(range(len(good)),4):
            if i>j:
                continue
            a,t,d,e=(good[u] for u in (i,j,k,l))
            P=(d*(d-a)*(d-t))**2
            B=2*P*(one/d+one/(d-a)+one/(d-t))
            if B==0:
                continue
            f,Jf,mm,Jmm=herm((a,t,d),e)
            vs=[v[u] for u in (i,j,k)]
            W,N=dot(vs,f),dot(vs,Jf)-v[l]
            if W==0:
                continue
            f2,J2,_,_=herm((a,t),d)
            rows=[]
            for idx in range(2):
                if direct:
                    h=(one if idx==0 else zero,one if idx==1 else zero,
                       J2[idx]-(P/B)*f2[idx])
                    ch=[r*a for r,a in zip((a,t,d),h)]
                    delta=N/W
                    he=dot(h,Jf)-delta*dot(h,f)
                    rows.append((delta*dot(ch,f)-dot(ch,Jf)+e*he,
                                 delta*(dot(h,mm)+he)-dot(h,Jmm)))
                else:
                    h=(B if idx==0 else zero,B if idx==1 else zero,B*J2[idx]-P*f2[idx])
                    ch=[(r-e)*a for r,a in zip((a,t,d),h)]
                    U=N*dot(ch,f)-W*dot(ch,Jf)
                    V=N*(W*(dot(h,mm)+dot(h,Jf))-N*dot(h,f))-W*W*dot(h,Jmm)
                    rows.append((U,V))
            D=rows[0][0]*rows[1][1]-rows[1][0]*rows[0][1]
            ntry+=1
            if D!=0:
                if not direct:
                    D=D/(B*B*W**3)
                signature.update(repr((pars,m,(i,j,k,l),D.to_list())).encode()+b"\n")
                statistics[m]+=1
                break
        else:
            raise AssertionError((p,pars,"no fourth witness"))
    n=p**(len(base)-1)
    assert sum(statistics.values())==n
    print(f"{p}: {n} coefficient residues; {repeats} repeated reductions; {zeros} zero-root reductions.")
    print(f"{p}: all fourth witnesses passed in {ntry} roles; split degrees {sorted(statistics.items())}.")
    print(f"{p}: normalized witness digest {signature.hexdigest()}.")


if __name__=="__main__":
    assert sys.argv[1:] in ([],["direct"])
    census(17,False,bool(sys.argv[1:]))
