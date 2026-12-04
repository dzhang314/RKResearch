"""Exact algebraic crossing: old scalar/mark row spans the high target, no numerical roots."""
from core import *
def select(eta):
    Vu,Vt=R(u)/s,R(t)/eta
    lam=(fun(4,R)+fun(4,G)*Vu)/nz(fun(5,R)+fun(5,G)*Vu+L*(Vt-Vu)/(t-u))
    return lam,mobius(eta,lam=lam)
def exact_ready(eta,y):
    lam,x=select(eta)
    A,p6,x,y,q5,q4,r3b,HH,r4,r3,dx=make(eta,x,y)
    ck(r3b[-1]/q4[-1]-lam)
    w=minus(r4,sc(q5,lam));ck(w[-1]);w=w[:-1]
    d=minus(r3,sc(r4,lam))
    k=d[-1]/nz(q5[-1]);nz(k)
    vrow=minus(d[:-1],sc(q5[:-1],k))
    p6new=sc(minus(w,conj(A,vrow)),O/k)
    f,_=v.engine(A)
    for n,t in v.T[:37]:
        ck(v.ev(p6new,f(t))-v.beta(n-1,6))
    A14=act(A,q5,p6new,x);A15=act(A14,q4,q5,y)
    for m,K,q,B in ((6,6,p6new,A),(5,7,q5,A14),(4,7,r4,A14),(3,7,r3,A14),(4,8,q4,A15),(3,8,r3b,A15)):
        for a in scores(B,q,m,K).values():ck(a)
    print('exact crossing x14',x.str(15),'lambda',lam.str(15),'dx',dx.str(13),'H_y',HH[-1].str(13))
    print('q5_14',q5[-1].str(16),'q4_15',q4[-1].str(16),'r3_15',r3b[-1].str(16),'all 200 third and fourth Beta inputs verified')
    return A15,q4,r3b,HH,x

def advance(eta,y,z):
    A15,q4,r3b,HH,x=exact_ready(eta,y)
    q3,H_z=add_calc(A15,3,z,r3b,q4,HH)
    A16=act(A15,q3,q4,z)
    for a in scores(A16,q3,3,9).values():ck(a)
    print('nonunit strict 16th',z.str(8),'third-Beta mass',q3[-1].str(16),
          'H_z',H_z.str(13),'all 486 original tree conditions verified')
    return A16,q3,HH+[H_z]
def unscaled_replay():
    """Independent catalog (leaf grafting) and unnormalized RK recursion."""
    from functools import lru_cache
    from math import prod
    @lru_cache(None)
    def size(t):return 1+sum(size(u)for u in t)
    @lru_cache(None)
    def density(t):return size(t)*prod(density(u) for u in t)
    def attach(t):
        yield tuple(sorted(t+((),)))
        for j,u in enumerate(t):
            for w in attach(u):yield tuple(sorted(t[:j]+(w,)+t[j+1:]))
    forest=[{()}]
    for _ in range(8):forest.append({q for t in forest[-1] for q in attach(t)})
    A15,q4,r3,HH,_=exact_ready(v.rational(1,200),v.rational(3,5))
    z=v.rational(7,10);q3,_=add_calc(A15,3,z,r3,q4,HH)
    A16=act(A15,q3,q4,z)
    for A,rows,h,wanted in ((A15,((q4,4),(r3,3)),8,200),(A16,((q3,3),),9,486)):
        @lru_cache(None)
        def phi(t):
            ch=[phi(u) for u in t]
            return [prod((v.ev(r,c[:i]) for c in ch),start=O)for i,r in enumerate(A)]
        count=0
        for layer in forest[:h]:
            for t in layer:
                n=size(t)
                for q,m in rows:ck(v.ev(q,phi(t))-v.beta(n-1,m)*n/density(t))
                count+=1
        assert count==wanted
        print('independent original/unscaled rooted replay:',count,'inputs, Beta shifts',[m for q,m in rows])
if __name__=="__main__":
    advance(v.rational(1,200),v.rational(3,5),v.rational(7,10))
    unscaled_replay()
