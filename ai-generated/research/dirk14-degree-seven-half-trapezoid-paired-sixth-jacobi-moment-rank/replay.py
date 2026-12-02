#!/usr/bin/env python3
"""Actual old read identities and a degree-preserving full-moment exclusion."""
from hashlib import sha256
from importlib.util import module_from_spec,spec_from_file_location
from itertools import permutations
from math import prod
from pathlib import Path
from flint import fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
from sympy import Matrix,Poly,QQ,Rational as Q,jacobi

base=Path(__file__).resolve().parents[1]/"dirk14-degree-seven-half-trapezoid-paired-sixth-print-old"
assert sha256((base/"SHA256SUMS").read_bytes()).hexdigest()==(
    "30f2a6bd64efdb975e282fd146bf1490cb7bc4b878516dc20fea622ce0419935"
)
spec=spec_from_file_location("paired_old",base/"replay.py")
old=module_from_spec(spec)
spec.loader.exec_module(old)
Y=(Q(2,5),Q(6,7))
t=old.t
cn=[7,-189,1575,-5775,10395,-9009,3003]


def old_contact(t,case):
    if case==0:
        N=-23*t**3*(t-1)**3*(25*t**3+26*t**2-96*t+48)
        D=1890*(245*t**3-425*t**2+210*t-24)
    else:
        N=23*t**3*(t-1)**3*(55*t**3-170*t**2+160*t-48)
        D=1890*(245*t**3-409*t**2+194*t-24)
    return N,D


def characteristic_zero():
    J=Poly(jacobi(6,1,1,2*t-1),t,domain=QQ)
    assert J.all_coeffs()[::-1]==cn
    assert all((J*Poly((t-1)*t**k,t,domain=QQ)).integrate().eval(1)==0
               for k in range(1,7))
    e=old.first_nine()
    c,F,rho,Ad=(e[k] for k in ("c","F","rho","Ad"))
    assert rho[0]==rho[7]==Ad[0]==Ad[7]==0
    j=[i for i in range(9) if i not in (0,7)]
    v=Matrix([[f[i] for i in j] for f in F])
    assert v.rank()==6
    assert v.col_join(Matrix([[c[i]**2*F[-2][i] for i in j]])).rank()==7
    L=v.nullspace()
    assert len(L)==1
    lane=L[0]
    lead=sum(k*rho[i] for k,i in zip(lane,j))
    assert lead
    lane=lane/lead
    jt=lambda x:J.as_expr().subs(t,1-(1-t)*x)
    v0=Poly(sum(w*c[i]*jt(c[i]) for w,i in zip(lane,j)),t,domain=QQ)
    RY=[]
    for case,y in enumerate(Y):
        c,h,g,rows=old.old_ten(y)
        ry=old.print6(c,rows)[-1]
        assert ry and old.prior.dot(rows[-1],old.span(c,h,g)[-2])==old.eta*ry
        RY.append(ry)
        assert J.gcd(ry*v0-Poly(y*jt(y),t,domain=QQ))==Poly(1,t,domain=QQ)
        G,H=old.quot11(y)
        assert G.gcd(G.integrate())==Poly(t*(t-1)*(t-y),t,domain=QQ)
        N,D=map(lambda p:Poly(p,t,domain=QQ),old_contact(t,case))
        assert H*D==G*N
        assert G==Poly(Q(2,2415*1890)*t*(t-1)*(t-y),t,domain=QQ)*D
    assert RY==[Q(184,546875),Q(-184,28824005)]
    print("Exact old paired reads, singular row-11 exclusion and both dirty Jacobi coprimalities.")
    return RY


pa=list(permutations(range(5)))
sg=[(-1)**sum(u>v for j,u in enumerate(a) for v in a[j+1:]) for a in pa]


def horner(cs,x):
    z=0
    for c in reversed(cs):z=z*x+c
    return z


def candidates(p,case,sy,ry):
    F=fmpz_mod_poly_ctx(p)
    J=F(cn)
    assert J.degree()==6 and J.is_irreducible()
    K=fq_default_ctx(modulus=J,var="a")
    P=fq_default_poly_ctx(K)
    x,t=K.gen(),P.gen()
    assert all(int(z.q)%p for z in (sy,ry))
    y=K(int(sy.p))/int(sy.q)
    ry=K(int(ry.p))/int(ry.q)
    N,D=old_contact(t,case)
    ay=1-(1-x)*y
    R=y*horner(cn,ay)*N-ry*t*D*horner(cn,1-(1-x)*t)
    R,rem=divmod(R,t*(t-1))
    assert not rem and R.degree()==8 and R.leading_coefficient()
    R=R/R.leading_coefficient()
    return K,P,x,t,y,ay,R


def check_piece(K,P,a,t,y,ay,mod):
    def mul(x,y):
        return x*y % mod
    def inv(x):
        g,s,_=x.xgcd(mod)
        assert g.degree()==0
        return s/g[0]
    def hull(N):
        d=[P(1)]
        for z in N:
            res=[P(0)]*(len(d)+1)
            for j,c in enumerate(d):
                res[j]-=mul(c,z)
                res[j+1]+=c
            d=res
        return d
    def moment(v):
        bb=hull([P(1),P(a),P(ay),P(1)-(1-a)*t,P(v)])
        return [sum(c/(j+k+2) for j,c in enumerate(bb)) for k in range(8)]
    def dt(mat):
        ans=P(0)
        for perm,e in zip(pa,sg):
            z=P(e)
            for i,j in enumerate(perm):
                z=mul(z,mat[i][j])
            ans+=z
        return ans
    def dets(v):
        m=moment(v)
        L=[[m[j+i] for i in range(5)] for j in range(4)]
        return [dt(L+[[m[j+i+1]/(i+2) for i in range(5)]]) for j in (0,2)]
    vals=[dets(i) for i in range(6)]
    out=[[P(0) for k in range(6)] for _ in (0,2)]
    # Both five-by-five determinants have degree at most five in v.
    for i in range(6):
        b=hull([P(j) for j in range(6) if i!=j])
        d=prod(i-j for j in range(6) if i!=j)
        for j in range(2):
            for k in range(6):
                out[j][k]+=mul(b[k],vals[i][j])/d
    assert all(f[-1] for f in out)
    def trim(u):
        while u and not u[-1]:u.pop()
        return u
    def rem(a,b):
        a=a[:]
        iv=inv(b[-1])
        while len(a)>=len(b):
            x=mul(a[-1],iv)
            d=len(a)-len(b)
            for i,q in enumerate(b):
                a[d+i]-=mul(x,q)
            trim(a)
        return a
    a,b=out
    ds=[]
    while b:
        ds.append(len(b)-1)
        a,b=b,rem(a,b)
    assert len(a)==1 and a[0] and ds==[5,4,3,2,1,0]


if __name__=="__main__":
    RY=characteristic_zero()
    p=103
    assert all(n%p for n in range(1,30))
    for case,(sy,ry) in enumerate(zip(Y,RY)):
        K,P,a,t,y,ay,R=candidates(p,case,sy,ry)
        const,fac=R.factor()
        assert const==K(1) and prod(f**m for f,m in fac)==R
        assert all(m==1 and f.is_irreducible() for f,m in fac)
        dims=tuple(sorted(f.degree() for f,m in fac))
        assert dims==((1,1,3,3) if case==0 else (1,1,1,2,3))
        for f,m in fac:
            check_piece(K,P,a,t,y,ay,f)
        print(f"y={sy}, prime 103: old-11 factor degrees {dims}; both degree-five determinants coprime in every factor.")
