"""Exact arithmetic over the degree-eight splitting field of the fixed Lobatto clocks.

Compute two independently necessary chronological four-by-four minors, discard
only expressly guarded factors, and apply the Euclidean algorithm in K[z].
Requires python-flint (tested with 0.9.0).
"""

from itertools import permutations
from math import prod
from flint import fmpq_poly as P
import sys

W=P([0,1]); mod=P([30625,0,-2689500,0,3314190,0,-1197900,0,131769])
def aspoly(v):
    return v.w if isinstance(v,K) else P(v)
class K:
    __slots__=('w',)
    def __init__(self,v):
        self.w=v if isinstance(v,P) else aspoly(v)
    def __add__(a,b): return K(a.w+aspoly(b))
    __radd__=__add__
    def __neg__(a):return K(-a.w)
    def __sub__(a,b):return K(a.w-aspoly(b))
    def __rsub__(a,b):return K(aspoly(b)-a.w)
    def __mul__(a,b):
        f=a.w*aspoly(b)
        return K(f%mod if f.degree()>=8 else f)
    __rmul__=__mul__
    def __truediv__(a,b):
        b=aspoly(b);assert b
        if b.degree()==0:return K(a.w/b[0])
        g,v,_=b.xgcd(mod);assert g==1
        return a*K(v)
    def __rtruediv__(a,b):return K(b)/a
    def __bool__(a):return bool(a.w)
    def __eq__(a,b):return a.w==aspoly(b)
    def __repr__(a):return repr(a.w)
    def __pow__(a,n):
        assert n>=0
        if n==0:return K(1)
        s=K(1)
        while n:
            if n&1:s=s*a
            n//=2
            if n:a=a*a
        return s
w=K(W)
alpha=(363*w**4+330*w**2+875)/(4356*w**3-9900*w)
beta=(w-alpha)/2
a0=(1+alpha)/2;a1=1-a0;b0=(1+beta)/2;b1=1-b0
roots=[a0,a1,b0,b1,K(1)/2]
assert not 33*alpha**4-30*alpha**2+5 and not alpha**2+beta**2-K(10)/11
def ev(poly,x):
    s=0
    for a in poly[::-1]:s=s*x+a
    return s
def J(poly,x):
    return x*ev([a/(j+1) for j,a in enumerate(poly)],x)
def monic(xs):
    f=[K(1)]
    for x in xs:f=[a-x*b for a,b in zip([0]+f,f+[0])]
    return f
def setup(perm):
    a,q,c,d,e=[roots[j] for j in perm]
    nodes=[K(0),*roots,K(1)]
    def card(i):
        f=monic(j for j in nodes if j!=i);m=1/ev(f,i)
        return [m*u for u in f]
    l=[card(i) for i in (c,q,d,e)]
    bc,bq,bd,be=[J(f,K(1)) for f in l]
    F=monic(nodes[:-1]);Fa=monic(i for i in nodes if i!=a and i!=1)
    def G(i):return J(F,i)
    fpa=ev(Fa,a)
    KK=[(J(Fa,i)-G(i)*J(Fa,a)/G(a))/fpa for i in (c,q,d,e)]
    kc,kq,kd,ke=KK
    def first(p,i):return J(p,i)-G(i)*J(p,a)/G(a)
    def second(p):return J(p,q)-G(q)*(J(p,a)*(q-c)/(G(a)*(a-c))+J(p,c)*(q-a)/(G(c)*(c-a)))
    fc=[first(h,c) for h in l];fh=[first(h,q) for h in l];gh=[second(h) for h in l]
    adj=G(q)*(q-a)/(G(c)*(c-a))
    x,y,v,t=1-e,1-d,1-c,1-q
    tau=-t/(3*y-2*t);chi=y*(3*x-2*t)/(x*(3*y-2*t))
    hd=-bd*y*y/chi;he=-be*x*x
    bD=bd/hd;bE=be/he;Gq=bq*t*t/2;gD=(1+bD*y*y)/2
    # two true read pairs used to construct the selectors
    Bd=bd*y*y*kd/(2*chi);Be=be*x*x*ke/2
    E=lambda s:s/3+tau*(2*y/(3*x)-1)*(s-x)
    C=lambda z:2*(Bd*(y-t)*(y-z)+Be*(x-t)*(x-z))/(kc*(v-t))
    Q=lambda z:2*(Bd*(y-v)*(y-z)+Be*(x-v)*(x-z))/(t-v)
    guard=[(fn(K(0)),fn(K(1))-fn(K(0))) for fn in (C,Q)]
    guard+=[(-s,K(1)) for s in (x,y,v,t)]
    # Solve the three columns' last-three parts from these three real rows
    M=[[bq*t,bD*y,bE*x],[bq*t*t,bD*y*y,bE*x*x],[K(0),K(1),K(1)]]
    def invert(M):
        N=[row+[K(int(i==j)) for j in range(3)] for i,row in enumerate(M)]
        for j in range(3):
            k=next(i for i in range(j,3) if N[i][j]);N[k],N[j]=N[j],N[k]
            d=1/N[j][j];N[j]=[u*d for u in N[j]]
            for i in range(3):
                if i!=j:N[i]=[u-N[i][j]*v for u,v in zip(N[i],N[j])]
        return [r[3:] for r in N]
    M1=invert(M)
    rH=Gq*(-t*y/(3*x-2*t)*(2*t/3-x)-t*t/4)
    pp=lambda s:(s-y)*(s-x)
    L0=tau*y*y/(4*x)
    def calc(z,order):
        Cz,Qz=C(z),Q(z);hc=Cz/(v-z); zh=kq*(t-z)/Qz
        T=Cz*Qz*(z-v)*pp(z)
        ss=dict(C=v,R=t,I=z);bb=dict(C=bc/hc,R=K(0),I=K(0))
        ga={u:(1+bb[u]*s*s)/2 for u,s in ss.items()}
        ks=dict(C=K(0),I=K(0),R=-zh)
        def sel(arr):
            return {u:K(1) if u=='R' else zh if u=='H' else
              -prod(((t-k)/(s-k) for _,k in arr if k!=s), start=K(1)) if any(i==u for i,_ in arr) else K(0)
              for u,s in [('C',v),('I',z),('R',t),('H',t),('D',y),('E',x)]}
        Z6=sel([('I',z),('C',v),('D',y),('E',x)])
        Z7=sel([('I',z),('D',y),('E',x)])
        def trace(fs,Z):return sum((u*v for u,v in zip(fs,[Z['C']/hc,zh,Z['D']/hd,Z['E']/he])),K(0))
        fc0=hc*trace(fc,Z6);fh0=trace(fh,Z6);gh0=trace(gh,Z7)
        def build(edge):
            A={(i,j):K(0) for i in 'CRIHD' for j in 'CRI'}
            for h,(i,j) in enumerate(((1,0),(2,0),(2,1))):
                A[order[i],order[j]]=K(int(h==edge))
            for j in order:
                s=ss[j]; goals=[ga[j],bb[j]*s**3/3+E(s),tau*(s-x)]
                for i in order:
                    if A[i,j]:
                        goals[0]-=bb[i]*ss[i];goals[1]-=bb[i]*ss[i]**2;goals[2]-=1
                for i,row in zip('HD',M1):
                    A[i,j]=sum(u*v for u,v in zip(row,goals))
            def adv(i,Z):return sum((A[i,j]*Z[j] for j in order),K(0))
            fC=adv('C',Z6)-fc0;fH=adv('H',Z6)-fh0
            gH=adv('H',Z7)-gh0-adj*adv('C',Z7)/hc
            def read(j):
                s=ss[j]
                r=Gq*t*A['H',j]+gD*y*A['D',j]+sum((ga[i]*ss[i]*A[i,j] for i in order),K(0))-ga[j]*s*s/4
                return (r-rH*ks[j]-L0*(s-x))/pp(s)
            n0,n1,n2=[read(j) for j in order]
            return [fC,fH,gH,n0-n1,n1-n2]
        zero=build(-1);effects=[build(i) for i in range(3)]
        return [[(col[j]-zero[j])*T for col in effects]+[zero[j]*T] for j in range(5)]
    return calc,guard

def det(M):
    a,b,c,d=M
    # expand along first two rows
    ans=K(0)
    for i,j in [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]:
        k,l=(x for x in range(4) if x not in (i,j))
        vi=(a[i]*b[j]-a[j]*b[i])*(c[k]*d[l]-c[l]*d[k])
        ans+=vi if (i+j)%2 else -vi
    return ans
def interpolate(grid,ys):
    res=[K(0)];f=[K(1)]
    for z,u in zip(grid,ys):
        c=(u-ev(res,z))/ev(f,z)
        if len(res)<len(f):res.extend([K(0)]*(len(f)-len(res)))
        if c:res=[r+c*v for r,v in zip(res,f)]
        f=[a-z*b for a,b in zip([0]+f,f+[0])]
    while res and not res[-1]:res.pop()
    return res
def divroot(pol,z):
    if not pol:return None
    ys=[pol[-1]]
    for x in pol[-2::-1]:ys.append(x+z*ys[-1])
    if ys[-1]:return None
    return ys[-2::-1]
def run(perm,orders):
    calc,guard=setup(perm)
    grid=[z for z in range(2,70) if all(b*z+a for a,b in guard)][:43]
    assert len(grid)==43
    for o in orders:
        ds=[[],[]]
        for z in grid:
            M=calc(K(z),o)
            for li,rows in zip(ds,[(0,1,2,3),(0,1,3,4)]):li.append(det([M[i] for i in rows]))
        # The global pole clearing makes each row degree <=10. The determinant
        # degree bound is 40. Two evaluations are held out rather than assumed.
        ps=[interpolate(grid[:41],g[:41]) for g in ds]
        assert all(ev(poly,z)==value for poly,g in zip(ps,ds)
                   for z,value in zip(grid[41:],g[41:]))
        # Remove factors proven not to vanish at the true exterior.
        for j,poly in enumerate(ps):
            assert poly
            for a,b in guard:
                if not b:assert a;continue
                rz=-a/b
                while (q:=divroot(poly,rz)) is not None:poly=q
            ps[j]=poly
        assert all(ps)
        a,b=ps
        while b:
            a=list(a)
            d=1/b[-1]
            while len(a)>=len(b):
                k=len(a)-len(b);c=a[-1]*d
                for i,bi in enumerate(b):a[i+k]-=c*bi
                while a and not a[-1]:a.pop()
            a,b=b,a
        assert len(a)==1,(perm,o)
        print('PASS', ''.join(map(str,perm)),o,'degrees',len(ps[0])-1,len(ps[1])-1,'exact-gcd 1',flush=True)
def orbits():
    def transforms(pi):
        for s in [0,1]:
            for f in [0,1]:
                for g in [0,1]:
                    m=[2*s+f,2*s+(1-f),2*(1-s)+g,2*(1-s)+(1-g),4]
                    yield tuple(m[j] for j in pi)
    reps=set(min(transforms(pi)) for pi in permutations(range(5)))
    assert len(reps)==15
    return sorted(reps)
if __name__=='__main__':
 reps=orbits()
 st=int(sys.argv[1]) if len(sys.argv)>1 else 0;en=int(sys.argv[2]) if len(sys.argv)>2 else len(reps)
 for perm in reps[st:en]:run(perm,sys.argv[3:] or ['ICR','RCI','IRC','RIC'])
