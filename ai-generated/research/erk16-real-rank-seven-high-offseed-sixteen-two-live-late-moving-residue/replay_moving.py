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
def run(n,d,L,Z,G,K):
    inds=list(combinations(range(n),d))
    complements=[tuple(i for i in range(n) if i not in ss) for ss in inds]
    def vals(P):
        data=roots(P,n)
        if data is None:return None
        F,FP,rr=data
        left=right=F.one()
        powers=[[a**j for j in range(d+2)] for a in rr]
        lin=[FP([-a,F.one()]) for a in rr]
        for ss,offss in zip(inds,complements):
            J=FP.one()
            for j in ss:J*=lin[j]
            cs=list(J.coeffs())
            rem={}
            for j in offss:
                first=sum((v*powers[j][i]*inv[i+2] for i,v in enumerate(cs)),F.zero())
                second=sum((v*powers[j][i+1]*inv[i+3] for i,v in enumerate(cs)),F.zero())
                left*=first
                rem[j]=(first,second)
            for j,k in permutations(offss,2):
                a_1,a_2=rem[j]
                right*=a_2-rr[k]*a_1
        return base(left),base(right)
    xs=[];left=[];right=[]
    for t in range(p):
        values=vals(G+t*K)
        if values is None:continue
        xs.append(t);left.append(values[0]);right.append(values[1])
        if len(xs)==Z+1:break
    assert len(xs)==Z+1
    l=interp(xs[:L+1],left[:L+1]);z=interp(xs,right)
    assert l.degree()==L and z.degree()==Z
    assert all(int(l(x))==y for x,y in zip(xs[L+1:],left[L+1:]))
    g=l.gcd(z)
    assert g==1
    print(p,(n,d),"rows",len(xs),"degrees",l.degree(),z.degree(),"gcd",g.degree(),flush=True)
run(8,4,280,1050,
    monic([1,-80,1540,-12320,50050,-112112,140140,-91520,24310],24310,0),
    monic([-1,63,-945,5775,-17325,27027,-21021,6435],6435,0))
run(7,3,120,480,
    monic([-1,35,-385,1925,-5005,7007,-5005,1430],1430,1),
    monic([1,-27,225,-825,1485,-1287,429],429,1))
