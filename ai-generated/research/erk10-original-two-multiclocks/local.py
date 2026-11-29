#!/usr/bin/env python3
from replay import *
from functools import reduce
from math import prod

def polyfield(P, Y, X, f):
    if S.degree(f,X)==1:
        sv=S.solve(f,X)[0]
        return S.Poly(P.subs(X,sv),Y,domain=S.QQ)
    K=S.QQ.algebraic_field(S.CRootOf(f,X,0))
    assert K.mod.degree()==S.degree(f,X)
    def cv(c):
        r=S.Poly(S.rem(c,f,X),X,domain=S.QQ)
        return K([S.QQ.convert(z) for z in r.all_coeffs()])
    return S.Poly.from_dict({k:cv(c) for k,c in S.Poly(P,Y).terms()},Y,domain=K)

def gd(polys):
    return reduce(lambda a,b:a.gcd(b),polys)

pr=227
roots=[i for i in range(pr) if L.subs(x,i)%pr==0]
assert roots==[24,51,177,204]
nodes=[0]+roots
dubs=[(2*a-1-b)%pr for a,b in permutations(nodes,2)]
bts=[(3*(1-q)**2-4*(2-a-b)*(1-q)+6*(1-a)*(1-b))%pr
     for a,b,q in permutations(nodes,3)]
assert len(dubs)==20 and len(bts)==60 and all(dubs+bts)
print("Lobatto doubled / triple full products",prod(dubs)%pr,prod(bts)%pr)

print("backend",GROUND_TYPES)
for eps in (0,1):
    print("origin score",eps)
    A,ms,Cx=setup(eps)
    assert all(a!=0 for a in A+ms+[Cx])
    ps=[S.resultant(ms[0],m,w) for m in ms[1:]+[Cx]]
    assert all(p!=0 for p in ps)
    first=[(int(S.degree(f,u)),e) for f,e in S.factor_list(ps[0],u)[1]]
    first_expected=[(1,4),(14,1),(42,1)] if eps==0 else [(1,1),(1,4),(3,1),(4,1),(10,1),(38,1)]
    assert first==first_expected
    print("first projection degrees/multiplicities",first)
    C=reduce(S.gcd,ps)
    factors=S.factor_list(C,u)[1]
    common=[(int(S.degree(f,u)),exp) for f,exp in factors]
    assert common==([(1,4),(14,1)] if eps==0 else [(1,4),(4,1),(10,1)])
    print("joint projection degrees/multiplicities",common)
    for f,exp in factors:
        df=S.degree(f,u)
        ps=[polyfield(m,w,u,f) for m in ms+[Cx]]
        g=gd(ps)
        if df==1:
            assert f==4*u-3 and g.as_expr()==(w*w-w/2+S.Rational(1,16)).expand()
            print("u=3/4: w-gcd (w-1/4)^2, excluded on regular chart")
        else:
            assert g.degree()==1 and polyfield(A[0],w,u,f).rem(g).is_zero
            print("degree",df,"field: w-gcd is linear and forces A0=0")
    ug,wg=S.Rational(3,4),S.Rational(1,4)
    GG=x*x-ss*x+ss/2-S.Rational(9,32)
    aa=[moment(x**(j+eps)*(x-1)*GG*(x-ug)*(x-wg)) for j in range(5-eps)]
    mm=[prim(aa[j]*aa[0]-aa[j-1]*aa[1],ss) for j in range(2,len(aa))]
    assert reduce(S.gcd,mm)==1
    print("singular slope: scalar minors gcd 1")
