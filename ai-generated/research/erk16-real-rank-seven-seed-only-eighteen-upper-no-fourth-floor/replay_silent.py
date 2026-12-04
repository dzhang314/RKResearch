from itertools import combinations, permutations
from math import lcm
from flint import fmpz, fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx
p=4001
assert fmpz(p).is_prime()
R=fmpz_mod_poly_ctx(p)
X=R.gen()
K7=R([-1,63,-945,5775,-17325,27027,-21021,6435])*pow(6435,-1,p)
K8=R([1,-80,1540,-12320,50050,-112112,140140,-91520,24310])*pow(24310,-1,p)
inv=[0]+[pow(i,-1,p) for i in range(1,13)]
ctxs={}
inds=list(combinations(range(8),5))
allother=[tuple(i for i in range(8) if i not in ss) for ss in inds]
def roots(P):
    _,fac=P.factor()
    if any(e!=1 for _,e in fac):return None
    d=lcm(*(f.degree() for f,e in fac))
    if d not in ctxs:
        F=fq_default_ctx(p,d);ctxs[d]=(F,fq_default_poly_ctx(F))
    F,FP=ctxs[d]
    rr=[a for a,m in FP([int(v) for v in P.coeffs()]).roots()]
    assert len(rr)==8
    return F,FP,rr
def base(z):
    s=z.to_list()
    assert all(int(v)==0 for v in s[1:])
    return int(s[0]) if s else 0
def vals(P):
    rr0=roots(P)
    if rr0 is None:return None
    F,FP,rr=rr0
    V0=V1=F.one()
    powers=[[a**j for j in range(9)] for a in rr]
    lin=[FP([-a,F.one()]) for a in rr]
    H1=FP([-1,1])
    for ss, h in zip(inds,allother):
        J=FP.one()
        for j in ss:J*=lin[j]
        C=list(J.coeffs())
        tt={};mm={}
        for j in h:
            a=rr[j]
            P=[sum((v*powers[j][i+s+1]*inv[i+s+1] for i,v in enumerate(C)),F.zero()) for s in (1,2)]
            L=sum((v*powers[j][i]*inv[i+2] for i,v in enumerate(C)),F.zero())
            V0*=L
            W=J*H1
            for i in h:
                if i!=j:W*=lin[i]
            M=sum((v*inv[i+1] for i,v in enumerate(W.coeffs())),F.zero())
            tt[j]=P;mm[j]=M
        for j,k in permutations(h,2):
            V1*=mm[j]*tt[j][1]-mm[k]*(tt[k][1]-rr[j]*tt[k][0])
    return base(V0),base(V1)
def interp(xs,ys):
    h, basis=R.zero(), R.one()
    for x,y in zip(xs,ys):
        d=(y-int(h(x)))*pow(int(basis(x)),-1,p)%p
        h+=d*basis; basis*=X-x
    return h
xx=[]; yy=[];zz=[]
for t in range(p):
    a=vals(K8+t*K7)
    if a is None: continue
    xx.append(t);yy.append(a[0]);zz.append(a[1])
    if len(xx)%200==0:print("rows",len(xx),flush=True)
    if len(xx)==1135:break
assert len(xx)==1135
L=interp(xx[:211],yy[:211]); M=interp(xx,zz)
assert L.degree()==210 and all(int(L(x))==y for x,y in zip(xx[211:],yy[211:]))
G=L.gcd(M)
assert M.degree()==588 and G==1
print("degrees",L.degree(),M.degree(),"gcd",G.degree(),G.factor(),flush=True)
