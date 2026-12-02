"""Attach the actual nonaligned quartic prefix, and check two rooted enumerations."""
from mesh import *
from hashlib import sha256
from itertools import product
from functools import lru_cache

# Reuse the exact, audited actual signed transpose and literal full-row fusions.
p=src/'physical.py'
assert sha256(p.read_bytes()).hexdigest()=="c838cc6e929e1706e527fe373ba4ba06427b15105687e930e3b6c5aae5855b20"
from physical import splice


def reverse(B,a,tail,b,C):
    y,c,G,P,F,z=B
    B=([A(y)for y in y],[A(v)for v in c],[list(map(A,g))for g in G],
                  [list(map(A,p))for p in P],list(map(A,F)),A(z))
    Ys,Cs,rows,P,F,z=finish4(B,[*zip([v/a for v in tail],C[6:]),(O,O)],A,eq)
    raw=[[],[O],[],[O],[]]
    raw+=[[v-sum(g,Z),g[0],Z,Z,Z,*g[1:]]for v,g in zip(Ys[1:],rows[1:])]
    raw+=[[O/a]+[Z]*14]
    ay=[Z,O,Z,O,Z,*Ys[1:],O/a]
    l=[O,O,-O,-O,b[0],*b[3:],b[2],b[1]]
    assert len(raw)==len(ay)==len(l)==16
    for k,(g,t)in enumerate(zip(raw,ay)):
        eq(sum(g,Z)-t)
        assert len(g)<=k and all(j>=len(g) or g[j].is_zero()for j in (2,3,4,14,15))
    V0={'':([O]*16,O,[Z])}
    ia=[*range(5,15)]
    for n in range(1,5):
        for ww in product("LY",repeat=n):
            w=''.join(ww)
            p,cn,h=V0[w[1:]]
            if w[0]=='Y':r=([u*v for u,v in zip(p,ay)],cn,[Z,*h])
            else:
                c=[Z]
                for i,v in enumerate(h):
                    if not v.is_zero():
                        assert i<3
                        c=add(c,scale(P[i+3],v),Z)
                if n>1:
                    c=add(c,scale(P[n-2],cn),Z)
                if n==3 and len(c)>3:
                    for v in c[3:]:eq(v)
                    c=c[:3]
                r=([dot(g,p,Z)for g in raw],cn/n,c)
            V0[w]=r
            p,cn,h=r
            assert all(v.is_zero()for v in h[n:])
            for i,t,g in zip(ia,Ys[1:],Cs[1:]):
                eq(p[i]-cn*t**n-ev(h,t,Z)/g)
            eq(p[1]-p[3])
            eq(p[0]-p[2])
            if n<=3:eq(p[1]-p[14])
    p=V0['LYYY'][0]
    eq(p[1]-p[14]-z)
    nz(p[1]-p[14])
    assert len(V0)==31
    print('all 31 actual original words through four; first actual old/L separation only at grade four')
    return raw,ay,l


@lru_cache(None)
def size(t):return 1+sum(map(size,t))
@lru_cache(None)
def fact(t):return size(t)*prod(map(fact,t))
@lru_cache(None)
def name(t):return '['+''.join(map(name,t))+']'
@lru_cache(None)
def graft(t):
    z={tuple(sorted(t+((),)))}
    for i,s in enumerate(t):
        z.update(tuple(sorted(t[:i]+(r,)+t[i+1:])) for r in graft(s))
    return z

def audit_trees(A,b):
    @lru_cache(None)
    def vec(t):return [prod(z)for z in zip(*(flow(u)for u in t))]if t else [O]*20
    @lru_cache(None)
    def flow(t):return [dot(a,vec(t),Z)for a in A]
    @lru_cache(None)
    def at(t,i):
        return prod(sum((x*at(u,j)for j,x in enumerate(A[i])if not x.is_zero()),Z)for u in t)
    level=[()];p=[]
    for n in range(1,11):
        for t in level:eq(dot(b,vec(t),Z)-O/fact(t))
        p.extend(level)
        level=sorted({r for t in level for r in graft(t)})
    assert len(p)==1205 and len(level)==1842
    all0=[]
    for n in range(1,11):
        def choose(i,r,head):
            if not r:yield tuple(sorted(head))
            else:
                for j in range(i,len(all0)):
                    x=all0[j];u=size(x)
                    if u>r:break
                    yield from choose(j,r-u,head+(x,))
        P=sorted(set(choose(0,n-1,())))
        for t in P:eq(sum((w*at(t,j)for j,w in enumerate(b)),Z)-O/fact(t))
        all0.extend(P)
    assert len(all0)==1205 and set(all0)==set(p)
    for t in level:
        v=dot(b,vec(t),Z)-O/fact(t)
        if 0 not in v:
            w=sum((s*at(t,j)for j,s in enumerate(b)),Z)-O/fact(t)
            nz(w);eq(v-w)
            print('two independent ordinary rooted audits through order ten: 1205 + 1205')
            print('separate order-eleven failure',name(t),v.str(24))
            return
    raise ValueError('no separated next condition')

if __name__=='__main__':
    B,a,T,b,C=mesh()
    audit_trees(*splice(a,*reverse(B,a,T,b,C)))
