"""Independent FLINT exact arithmetic for the two homogeneous forms charts."""
from flint import nmod_poly as P,nmod_mpoly_ctx as CTX,nmod_mat as M
from itertools import permutations
from math import prod
D=[1,-27,225,-825,1485,-1287,429]
def setup(p,t,A,roots):
    x=P([0,1],p);D0=P(D,p);G=x*D0
    rs=[r for r in roots if r not in (t,A)]
    pb,rem=divmod(D0,(x-t)*(x-A));assert rem.is_zero()
    pb=pb*pow(429,-1,p)
    cards=[];W=[]
    for r in rs:
        q,rem=divmod(pb,x-r);assert rem.is_zero()
        Gq,rem=divmod(G,x-r);assert rem.is_zero()
        zeta=Gq.integral()(A)/Gq(r)
        cards.append(q/q(r))
        W.append(int(zeta*pb.derivative()(r)*(r-t)))
    assert int(pb(0))!=0 and all(v!=0 for v in W)
    return pb,rs,cards,W

def mons(d):
    return [(i,j,d-i-j) for i in range(d+1) for j in range(d+1-i)]
def spread(F,ctx,deglist,m):
    ls=mons(m);inds={a:i for i,a in enumerate(ls)};rows=[]
    for f,d in zip(F,deglist):
        for w in mons(m-d):
            row=[0]*len(ls)
            for r,c in f.to_dict().items():
                row[inds[tuple(a+b for a,b in zip(r,w))]]=int(c)
            rows.append(row)
    return rows
def forms(p,th,A,roots,origin):
    ctx=CTX.get(('b','d','e'),p)
    b,d,e=ctx.gens()
    pb,om,Cards,W=setup(p,th,A,roots)
    x=P([0,1],p)
    zero=0*b;one=zero+1
    ls=[b+d*r+e*r*r for r in om]
    def add(f,g):
        return [(f[i] if i<len(f) else zero)+(g[i] if i<len(g) else zero)
                for i in range(max(len(f),len(g)))]
    def sc(f,c):return [v*c for v in f]
    def mul(f,g):
        v=[zero]*(len(f)+len(g)-1)
        for i,x in enumerate(f):
            for j,y in enumerate(g):v[i+j]=v[i+j]+x*y
        return v
    def ev(f,z):
        a=zero
        for q in reversed(f):a=a*z+q
        return a
    def J(f):return [zero]+[c*pow(i,-1,p) for i,c in enumerate(f,1)]
    def cpol(f):return [zero+int(q) for q in f.coeffs()]
    card=[cpol(k) for k in Cards];pp=cpol(pb)
    U=[zero]*4
    for k,l,W0 in zip(card,ls,W):
        U=add(U,sc(k,l*pow(W0,-1,p)))
    h=cpol(x*(x-th))
    J0=J(mul(h,pp))
    if origin:
        U=add(U,sc(pp,-U[0]*pow(int(pb(0)),-1,p)))
        assert U[0].is_zero()
        U=U[1:]
        Ju=J(mul(h,U))
    else:
        Ju=J(mul(cpol(x-th),add(sc(pp,429*U[0]),sc(U,-429*int(pb(0))))))
    def fit(Jp):
        B=[zero]*4
        for j,(r,w,k) in enumerate(zip(om,W,card)):
            a=ev(Jp,r)*w*(r if origin else 1)*prod(ls[:j]+ls[j+1:],start=one)
            B=add(B,sc(k,a))
        return B
    B0=fit(J0);Bu=fit(Ju)
    ff=(B0[0],Bu[0]) if origin else (B0[3],Bu[3])
    return (*ff,ev(J0,th)*ev(Bu,th)-ev(Ju,th)*ev(B0,th)),ctx,om

if __name__=='__main__':
    for p in (1237,1361,202751,202987):
        D0=P(D,p)
        roots=sorted(int(-q[0]/q[1]) for q,m in D0.factor()[1] if q.degree()==1 and m==1)
        assert len(roots)==6 and D0.gcd(D0.derivative()).degree()==0
        for origin in (False,True):
            count=0
            for th,A in permutations(roots,2):
                F,ctx,om=forms(p,th,A,roots,origin)
                for r,d in zip(F,(3,4,4)):
                    assert all(sum(k)==d for k in r.to_dict()) and not r.is_zero()
                rows=spread(F,ctx,[3,4,4],7)
                assert len(rows)==35 and len(rows[0])==36
                assert M(rows,p).rank()==30,(p,th,A,origin)
                count+=1
            assert count==30
            print(f"FLINT {p} early numeric-origin head={origin}: {count} ordered pairs, rank 30.")
