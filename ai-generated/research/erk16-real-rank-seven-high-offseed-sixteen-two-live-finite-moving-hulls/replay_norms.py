from fractions import Fraction as Q
from itertools import combinations, permutations
from math import lcm
from flint import fmpz, fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx

p=4001
assert fmpz(p).is_prime()
R=fmpz_mod_poly_ctx(p)
X=R.gen()
inv=[0]+[pow(i,-1,p) for i in range(1,13)]
ctxs={}
def reduce(v):
    return v.numerator*pow(v.denominator,-1,p)%p
def monic(NUM,D,left_weight):
    K=[Q(x,D) for x in NUM]
    assert K[-1]==1
    n=len(K)-1
    assert all(sum(Q(v,(i+j+left_weight+1)*(i+j+left_weight+2)) for i,v in enumerate(K))==0 for j in range(n))
    return R(list(map(reduce,K)))
def roots(P,n):
    _,fac=P.factor()
    if any(e!=1 for _,e in fac):return None
    d=lcm(*(f.degree() for f,e in fac))
    if d not in ctxs:
        F=fq_default_ctx(p,d);ctxs[d]=(F,fq_default_poly_ctx(F))
    F,FP=ctxs[d]
    rr=[a for a,m in FP([int(v) for v in P.coeffs()]).roots()]
    assert len(rr)==n
    return F,FP,rr
def base(z):
    s=z.to_list()
    assert all(int(v)==0 for v in s[1:])
    return int(s[0]) if s else 0
def interp(xs,ys):
    h,basis=R.zero(),R.one()
    for x,y in zip(xs,ys):
        d=(y-int(h(x)))*pow(int(basis(x)),-1,p)%p
        h+=d*basis;basis*=X-x
    return h

n=8;d=4
G=monic([1,-44,616,-4004,14014,-28028,32032,-19448,4862],4862,1)
K=monic([-1,35,-385,1925,-5005,7007,-5005,1430],1430,1)
K6=monic([1,-27,225,-825,1485,-1287,429],429,1)
inds=list(combinations(range(n),d))
off=[tuple(i for i in range(n) if i not in ss) for ss in inds]
def vals(P):
    data=roots(P,n)
    if data is None:return None
    F,FP,rr=data
    v0=v1=v2=F.one()
    pw=[[a**j for j in range(d+1)] for a in rr]
    lin=[FP([-a,F.one()]) for a in rr]
    for ss,H in zip(inds,off):
        J=FP.one()
        for j in ss:J*=lin[j]
        cs=J.coeffs()
        U={};V={}
        for j in H:
            U[j]=sum((c*pw[j][i]*inv[i+2] for i,c in enumerate(cs)),F.zero())
            V[j]=sum((c*pw[j][i]*inv[i+3] for i,c in enumerate(cs)),F.zero())
            v0*=U[j];v1*=V[j]
        for j,k in permutations(H,2):
            v2*=rr[j]*V[j]-rr[k]*U[j]
    return base(v0),base(v1),base(v2)
xs=[];vals0=[];vals1=[];vals2=[]
for t in range(p):
    v=vals(G+t*K)
    if v is None:continue
    xs.append(t);vals0.append(v[0]);vals1.append(v[1]);vals2.append(v[2])
    if len(xs)==281:
        A=interp(xs,vals0);B=interp(xs,vals1)
        g=A.gcd(B)
        assert A.degree()==B.degree()==280 and g==1
        print(p,"second ghost",A.degree(),B.degree(),"gcd",g.degree(),flush=True)
    if len(xs)==1051:break
assert len(xs)==1051
C=interp(xs,vals2);g=A.gcd(C)
assert C.degree()==1050 and g==1
print(p,"first ghost",A.degree(),C.degree(),"gcd",g.degree(),flush=True)
assert all(int(A(t))==u and int(B(t))==v for t,u,v in zip(xs,vals0,vals1))
