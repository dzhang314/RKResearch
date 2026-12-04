from itertools import combinations
from math import comb, lcm
from flint import fmpq, fmpq_poly, fmpq_mat, fmpz, fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx
p = 4001
assert fmpz(p).is_prime()
R = fmpz_mod_poly_ctx(p)
def moment(i):
    return fmpq(1, (i+2)*(i+3))
def ortho(j):
    M=fmpq_mat([[moment(i+k) for k in range(j)] for i in range(j)])
    B=fmpq_mat([[-moment(i+j)] for i in range(j)])
    ans = M.solve(B)
    P = fmpq_poly([ans[i,0] for i in range(j)]+[1])
    assert all(sum(c*moment(i+k) for k,c in enumerate(P.coeffs())) == 0 for i in range(j))
    return P
Kq = {j:ortho(j) for j in (6,7)}
assert Kq[6].gcd(Kq[7]) == 1
def mod(x):
    return int(x.p) * pow(int(x.q), -1, p) % p
K={j:R([mod(x) for x in u.coeffs()]) for j,u in Kq.items()}
ctx={}
def roots(P):
    _, fac = P.factor()
    if any(e!=1 for _,e in fac): return None
    d=lcm(*(f.degree() for f,e in fac))
    if d not in ctx:
        F=fq_default_ctx(p,d); ctx[d]=(F,fq_default_poly_ctx(F))
    F,FP=ctx[d]
    rr=[a for a,e in FP([int(t) for t in P.coeffs()]).roots()]
    assert len(rr)==P.degree()
    return F,FP,rr
def base(a):
    v=[int(t) for t in a.to_list()]
    assert all(s==0 for s in v[1:])
    return v[0] if v else 0
def fixed():
    F,FP,rr=roots(K[6])
    assert all(a not in (F.zero(),F.one()) for a in rr)
    pr=[]; count=[]
    for seed in (False,True):
        d=2 if seed else 3
        P=F.one(); ell=0
        for S in combinations(range(6),d):
            J=FP.gen() if seed else FP.one()
            for j in S:J*=FP([-rr[j],F.one()])
            for i,a in enumerate(rr):
                if i in S: continue
                P*=sum((v*a**k*pow(k+2,-1,p) for k,v in enumerate(J.coeffs())),F.zero())
                ell+=1
        pr.append(base(P)); count.append(ell)
    assert count==[60,60] and all(pr)
    print('fixed K6, first-live normalized left test:',count,pr,flush=True)
fixed()
def norms(P):
    tmp=roots(P)
    if tmp is None: return None
    F,FP,rr=tmp
    live=([F.one()]*2)
    seed=([F.one()]*3)
    for d in (3,4):
        for S in combinations(range(7),d):
            J=FP.one()
            for j in S:J*=FP([-rr[j],F.one()])
            for i,a in enumerate(rr):
                if i in S: continue
                first=sum((v*a**k*pow(k+2,-1,p) for k,v in enumerate(J.coeffs())),F.zero())
                Q=FP.one()
                for j in S:Q*=FP([a-rr[j],1-a])
                if d==3:
                    # Q includes the literal zero factor in the original seed-origin case.
                    second=sum((v*a**k*pow(k+3,-1,p) for k,v in enumerate(J.coeffs())),F.zero())
                    Q*=FP([a,1-a])
                last=sum((v*pow((k+1)*(k+2),-1,p) for k,v in enumerate(Q.coeffs())),F.zero())
                if d==3:
                    for j,u in enumerate((first,second,last)):seed[j]*=u
                else:
                    live[0]*=first;live[1]*=last
    return [base(u) for u in seed+live]
def interp(xx,yy):
    X=R.gen()
    u,prod=R.zero(),R.one()
    for x,y in zip(xx,yy):
        u+=(y-int(u(x)))*pow(int(prod(x)),-1,p)*prod
        prod*=X-x
    return u
xx=[]; ys=[[] for _ in range(5)]
deg=[120,120,140,120,120]
for t in range(p):
    z=norms(K[7]+t*K[6])
    if z is None: continue
    xx.append(t)
    for l,x in zip(ys,z): l.append(x)
    if len(xx)==1+max(deg): break
assert len(xx)==1+max(deg)
polys=[interp(xx,y) for y in ys]
assert [P.degree() for P in polys]==deg
Gs=[polys[0].gcd(polys[1]).gcd(polys[2]),polys[3].gcd(polys[4])]
print('Lobatto-pencil quartic, seed origin:',deg[:3],'gcd',Gs[0],flush=True)
print('Lobatto-pencil quartic, live origin:',deg[3:],'gcd',Gs[1],flush=True)
assert all(G==1 for G in Gs)
