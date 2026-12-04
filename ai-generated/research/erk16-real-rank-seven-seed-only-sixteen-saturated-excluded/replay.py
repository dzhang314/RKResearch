"""Exact saturated right-port arithmetic over Q and at the prime 4001."""
from itertools import combinations, permutations
from math import comb, lcm
from flint import fmpq, fmpq_poly, fmpz, fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx

p=4001
assert fmpz(p).is_prime()
R=fmpz_mod_poly_ctx(p)
X=R.gen()
Xq=fmpq_poly([0,1])
Kq={
    7:fmpq_poly([-1,63,-945,5775,-17325,27027,-21021,6435])/6435,
    8:fmpq_poly([1,-80,1540,-12320,50050,-112112,140140,-91520,24310])/24310,
}
for d,Q in Kq.items():
    assert Q.degree()==d and Q[d]==1
    assert all(sum(v/((j+k+1)*(j+k+2)) for j,v in enumerate(Q.coeffs()))==0 for k in range(d))
assert Kq[7].gcd(Kq[8])==1
K={k:R([int(v.p)*pow(int(v.q),-1,p)%p for v in Q.coeffs()]) for k,Q in Kq.items()}
inv=[0]+[pow(i,-1,p) for i in range(1,13)]
ctxs={}
def roots(P):
    _,fact=P.factor()
    if any(e!=1 for _,e in fact):return None
    d=lcm(*(f.degree() for f,e in fact))
    if d not in ctxs:
        F=fq_default_ctx(p,d)
        ctxs[d]=F,fq_default_poly_ctx(F)
    F,FP=ctxs[d]
    rr=[r for r,m in FP([int(v) for v in P.coeffs()]).roots() if m==1]
    assert len(rr)==P.degree()
    return F,FP,rr

def base(z):
    s=z.to_list()
    assert all(int(v)==0 for v in s[1:])
    return int(s[0]) if s else 0

def interp(xs,ys):
    h,B=R.zero(),R.one()
    for x,y in zip(xs,ys):
        a=(y-int(h(x)))*pow(int(B(x)),-1,p)%p
        h+=a*B
        B*=X-x
    return h

def reflected(F,FP,rr,ss,beta):
    Q=FP.one()
    for j in ss:Q*=FP([1-rr[j],beta-1])
    return [sum((v*inv[i+k+2] for i,v in enumerate(Q.coeffs())),F.zero())
            for k in (0,1)]

def fixed_k7():
    F,FP,rr=roots(K[7])
    assert all(a not in (F.zero(),F.one()) for a in rr)
    for d,want in ((3,(140,2058)),(4,(105,2231))):
        out,cnt=F.one(),0
        for ss in combinations(range(7),d):
            for i,b in enumerate(rr):
                if i not in ss:
                    out*=reflected(F,FP,rr,ss,b)[0]
                    cnt+=1
        assert (cnt,base(out))==want
        print('fixed K7',d,cnt,base(out),flush=True)

def cubic():
    C=fmpq_poly([fmpq(-4,35),fmpq(6,7),fmpq(-12,7),1])
    assert all(sum(v/(i+k+2) for i,v in enumerate(C.coeffs()))==0 for k in range(3))
    Kr={j:(-1)**j*Kq[j](1-Xq) for j in (7,8)}
    a=Xq
    scaled=[v*a**(3-i) for i,v in enumerate(C.coeffs())]
    P=[Kr[7]*Kr[8][i]-(Kr[8]*Kr[7][i] if i<8 else 0) for i in range(9)]
    for k in reversed(range(3,len(P))):
        z=P[k]
        for i,c in enumerate(scaled):P[k-3+i]-=z*c
        assert not P[k]
    assert [v.degree() for v in P[:3]]==[15,14,13]
    assert P[0].gcd(P[1]).gcd(P[2])==1
    print('moving reflected cubic: degrees 15 14 13, gcd 1',flush=True)

def quartic_vals(P):
    ans=roots(P)
    if ans is None:return None
    F,FP,rr=ans
    out=[F.one() for _ in range(3)]
    for ss in combinations(range(8),4):
        for i,b in enumerate(rr):
            if i not in ss:
                u,v=reflected(F,FP,rr,ss,b)
                out[0]*=u
                out[1]*=v
                out[2]*=u+v
    return [base(v) for v in out]

inds=list(combinations(range(8),5))
others=[tuple(i for i in range(8) if i not in ss) for ss in inds]
def quintic_vals(P):
    ans=roots(P)
    if ans is None:return None
    F,FP,rr=ans
    v0=v1=F.one()
    power=[[a**j for j in range(9)] for a in rr]
    lin=[FP([-a,F.one()]) for a in rr]
    H1=FP([-1,1])
    for ss,h in zip(inds,others):
        J=FP.one()
        for j in ss:J*=lin[j]
        C=list(J.coeffs())
        tt,mm={},{}
        for j in h:
            v0*=reflected(F,FP,rr,ss,rr[j])[0]
            tt[j]=[sum((v*power[j][i+s+1]*inv[i+s+1] for i,v in enumerate(C)),F.zero())
                   for s in (1,2)]
            Q=J*H1
            for k in h:
                if k!=j:Q*=lin[k]
            mm[j]=sum((v*inv[i+1] for i,v in enumerate(Q.coeffs())),F.zero())
        for j,k in permutations(h,2):
            v1*=mm[j]*(tt[j][1]-rr[j]*tt[j][0])-mm[k]*(tt[k][1]-rr[j]*tt[k][0])
    return base(v0),base(v1)

def samples(fn,cnt,width):
    xs,ys=[],[[] for _ in range(width)]
    for t in range(p):
        zz=fn(K[8]+t*K[7])
        if zz is None:continue
        xs.append(t)
        for j,v in enumerate(zz):ys[j].append(v)
        if len(xs)==cnt:break
    assert len(xs)==cnt
    return xs,ys

fixed_k7()
cubic()
xx,yy=samples(quartic_vals,281,3)
Q=[interp(xx,v) for v in yy]
assert [v.degree() for v in Q]==[280,280,280]
assert Q[0].gcd(Q[1]).gcd(Q[2])==1
print('moving reflected quartic: degrees 280 280 280, gcd 1',flush=True)
xx,yy=samples(quintic_vals,1135,2)
A=interp(xx[:211],yy[0][:211])
assert A.degree()==210 and all(int(A(x))==y for x,y in zip(xx[211:],yy[0][211:]))
B=interp(xx,yy[1])
assert B.degree()==588 and A.gcd(B)==1
print('moving quintic: degrees 210 588, gcd 1',flush=True)
