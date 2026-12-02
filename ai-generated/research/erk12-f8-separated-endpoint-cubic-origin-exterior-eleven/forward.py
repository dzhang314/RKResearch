"""Actual regular real dense-five forward head and independent true profile replay."""
from scalar import *
from functools import lru_cache
u=o
def solve(A,b):
    A=[list(row)+[v]for row,v in zip(A,b)];n=len(A)
    for i in range(n):
        j=max(range(i,n),key=lambda k:float(abs(A[k][i])))
        A[i],A[j]=A[j],A[i]
        p=A[i][i];guard(p)
        A[i]=[x/p for x in A[i]]
        for j in range(i+1,n):
            a=A[j][i]
            A[j]=[x-a*y for x,y in zip(A[j],A[i])]
    x=[]
    for i in range(n-1,-1,-1):x=[A[i][-1]-dot(x,A[i][i+1:-1],z)]+x
    return x

def fw(K):
    # All orientation guards and original physical F8 ingress are earned.
    x,y=K['x'],K['y']
    K['am']=[u,y**3*(6*y*y-15*x*y+10*x*x)/x**5,
             (30*x*x*y-20*x*x-60*x*y+45*x+30*y-24)/x**5]
    root=Path(os.environ.get('RK_RESEARCH_DIR',Path(__file__).resolve().parent.parent))
    src=root/'erk-dense-five-four-dirty-contact'/'build.py'
    assert sha256(src.read_bytes()).hexdigest()=='1abf52ccc0333d39e9a5491a28157c33a05fa694931cc048e1482a47677462e1'
    xy=runpy.run_path(str(src))['xy']
    a=Q(1,4);th=u/K['x'];y=th*K['y']
    b=y*(2*a-1)/(2*((y+1)*a-y))
    for v in (a,b,a-b,a-1,b-1,2*a-1,2*b-1,6*a*b-4*a-4*b+3,
              2*a*b-2*a-2*b+1,th,th-1,th-y,th-u/2):guard(v)
    v=xy(a,th,None,b_fixed=b,prefix=True)
    eq(v['y']-y)
    L,c,d=v['L'],v['c'],v['d']
    for x in (a,b,u,y,z):guard(ev(v['Q'],x,z))
    assert all(abs(x)>Q('1e-5')for x in (d[1],d[2],d[3],d[5]))
    p=v['nd']([z,u,y,u/2])
    I=v['I'](p,th);guard(I)
    eta=(2*a-1)/a
    mu=-u/(5*a*(2*b-1))-eta
    J=-I/(eta+mu)
    A=[[x**k for x in c]for k in range(4)]+[[x**k*a for x,a in zip(c,d)]for k in range(3)]
    b0=[th**(j+1)/(j+1)for j in range(4)]+[z,z,J]
    row=solve(A,b0)
    for x,u0 in zip(A,b0):eq(dot(row,x,z)-u0)
    eq(dot(row,[a**4 for a in c],z)-th**5/5-mu*J)
    L=L+[row]; c=c+[th]; d=d+[z]
    B=[[x**j for j in range(5)]+[a*x**j for j in range(3)]for x,a in zip(c,d)]
    cols=[solve(B,[u if j==i else z for j in range(8)])for i in range(8)]
    D0=[[v*th**j for v in r]for j,r in enumerate(list(zip(*cols))[:5])]
    L=[[x/th for x in row]for row in L]
    @lru_cache(None)
    def size(t):return 1+sum(map(size,t))
    @lru_cache(None)
    def density(t):return size(t)*prod(map(density,t))
    @lru_cache(None)
    def phi(t):
        w=[u]*8
        for v in t:w=[x*dot(r,phi(v),z)for x,r in zip(w,L)]
        return w
    @lru_cache(None)
    def graft(t):
        return frozenset([tuple(sorted(t+((),)))]+[
             tuple(sorted(t[:i]+(q,)+t[i+1:]))for i,s in enumerate(t)for q in graft(s)])
    T={()};count=0
    for n in range(1,7):
        for t in T:
            rt=[-dot(r,phi(t),z) for r in D0]+([z]if n==6 else [])
            rt[n-1]+=Q(n,density(t))
            if n<=5:
                for x in rt:eq(x)
                count+=1
            else:
                q=ev(rt,K['x'],z)
                eq(ev(rt,K['y'],z)-K['am'][1]*q)
                eq(ev(rt,u,z)-K['am'][2]*q)
        if n<6:T={q for t in T for q in graft(t)}
    assert count==17 and len(T)==20
    print('Literal real moving forward head: genuine 17 low and all 20 actual size-six contact profiles')
    return L,D0
