"""Exact exclusion of the nonstationary canonical Q-raw at original 16.

Arithmetic in the fixed Lobatto splitting field and the actual slope
quadratic algebra. Requires python-flint (tested with 0.9.0).
"""

from itertools import permutations,combinations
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
    def __hash__(a):return hash(repr(a.w))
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

class L:
    # T*T = u*T+v, where the fixed base K is the splitting field.
    __slots__=('s','t')
    u=v=K(0)
    def __init__(self,s=0,t=0):
        self.s=s if isinstance(s,K) else K(s)
        self.t=t if isinstance(t,K) else K(t)
    @staticmethod
    def cast(s):return s if isinstance(s,L) else L(s)
    def __add__(a,b):
        b=L.cast(b)
        return L(a.s+b.s,a.t+b.t)
    __radd__=__add__
    def __neg__(a):return L(-a.s,-a.t)
    def __sub__(a,b):return a+-L.cast(b)
    def __rsub__(a,b):return L.cast(b)+-a
    def __mul__(a,b):
        b=L.cast(b)
        ac=a.t*b.t
        return L(a.s*b.s+L.v*ac,a.s*b.t+a.t*b.s+L.u*ac)
    __rmul__=__mul__
    def inv(a):
        n=a.s*(a.s+L.u*a.t)-L.v*a.t*a.t
        assert n,('zero norm',a)
        return L((a.s+L.u*a.t)/n,-a.t/n)
    def __truediv__(a,b):
        b=L.cast(b)
        if not b.t:return L(a.s/b.s,a.t/b.s)
        return a*b.inv()
    def __rtruediv__(a,b):return L.cast(b)/a
    def __pow__(a,n):
        assert n>=0
        s=L(1)
        for _ in range(n):s=s*a
        return s
    def __bool__(a):return bool(a.s or a.t)
    def __repr__(a):return repr((a.s,a.t))
    def __eq__(a,b):
        b=L.cast(b)
        return a.s==b.s and a.t==b.t

def setup(perm):
    a,q,c,d,e=[roots[j] for j in perm]
    nodes=[K(0),*roots,K(1)]
    def card(i):
        f=monic(j for j in nodes if j!=i);m=1/ev(f,i)
        return [m*u for u in f]
    xx=(c,q,d,e)
    l=[card(i) for i in xx]
    bc,bq,bd,be=[J(f,K(1)) for f in l]
    F=monic(nodes[:-1]);Fa=monic(i for i in nodes if i!=a and i!=1)
    def G(i):return J(F,i)
    fpa=ev(Fa,a)
    jfa=J(Fa,a)/G(a)
    kc,kq,kd,ke=[(J(Fa,i)-G(i)*jfa)/fpa for i in xx]
    F6={i:[J(p,i)-G(i)*J(p,a)/G(a) for p in l] for i in (c,q)}
    F7=[J(p,q)-G(q)*(J(p,a)*(q-c)/(G(a)*(a-c))+J(p,c)*(q-a)/(G(c)*(c-a))) for p in l]
    adj=G(q)*(q-a)/(G(c)*(c-a))
    x,y,v,t=1-e,1-d,1-c,1-q
    ss0=[x,y,v,t]
    g2=2*y*(t-x);g1=2*t*(y-x)+x*y;g0=x*t
    L.u=-g1/g2;L.v=-g0/g2
    tau=L(0,1);x,y,v,t=[L(s) for s in ss0]
    bc,bq,bd,be,kc,kq,kd,ke=map(L,(bc,bq,bd,be,kc,kq,kd,ke))
    chi=1+2*tau*(y-x)/x
    hd=-bd*y*y/chi;he=-be*x*x
    bD=bd/hd;bE=be/he;Gq=bq*t*t/2;gD=(1+bD*y*y)/2
    Bd=bd*y*y*kd/2;Be=be*x*x*ke/2
    # Nonzero even if the exterior precedes a: this is the projected moment.
    (Bd*(y-v)*(y-t)+chi*Be*(x-v)*(x-t)).inv()
    E=lambda s:s/3+tau*(2*y/(3*x)-1)*(s-x)
    C=lambda z:2*(Bd*(y-t)*(y-z)/chi+Be*(x-t)*(x-z))/(kc*(v-t))
    Q=lambda z:2*(Bd*(y-v)*(y-z)/chi+Be*(x-v)*(x-z))/(t-v)
    guard=[(fn(L(0)),fn(L(1))-fn(L(0))) for fn in (C,Q)]
    guard+=[(-s,L(1)) for s in (x,y,v,t)]
    pp=lambda s:(s-y)*(s-x)
    L0=tau*y*y/(4*x)
    # For any column before d,e and not after R, solve the ordinary pair for d,e
    # and solve hA for R (or use its known chronological zero at column R).
    def invtail(r0,r1):
        D=(r1-x*r0)/((y-x)*bD*y);ee=(r0-bD*y*D)/(bE*x)
        return D,ee
    hR0,hR1=invtail(L(1)/2,E(t))
    assert hR0+hR1==tau*(t-x),'slope quadratic'
    rR=gD*y*hR0-t*t/8
    A_ED=gD/(bE*x)

    def calc(z,order):
        Cz,Qz=C(z),Q(z);hc=Cz/(v-z); zh=kq*(t-z)/Qz
        T=Cz*Qz*(z-v)*pp(z)
        ss=dict(C=v,H=t,I=z,R=t,D=y,E=x)
        bb=dict(C=bc/hc,H=bq,I=L(0),R=L(0),D=bD,E=bE)
        hh=dict(C=L(1),H=L(0),I=L(1),R=L(1),D=L(1),E=L(1))
        ga={j:(hh[j]+bb[j]*ss[j]**2)/2 for j in ss}
        def sel(arr):
            return {j:L(1) if j=='R' else zh if j=='H' else
              -prod(((t-k)/(s-k) for i,k in arr if i!=j),start=L(1)) if any(i==j for i,_ in arr) else L(0)
              for j,s in ss.items()}
        Z6=sel([('I',z),('C',v),('D',y),('E',x)])
        Z7=sel([('I',z),('D',y),('E',x)])
        def trace(fs,Z):return sum((L(u)*v for u,v in zip(fs,[Z['C']/hc,zh,Z['D']/hd,Z['E']/he])),L(0))
        fC=hc*trace(F6[c],Z6)
        fH=trace(F6[q],Z6)
        gH=trace(F7,Z7)
        def build(edge):
            A={(i,j):L(0) for i in ss for j in ss}
            for h,(i,j) in enumerate(((1,0),(2,0),(2,1))):
                A[order[i],order[j]]=L(int(h==edge))
            for j in order:
                s=ss[j]; r0=ga[j];r1=bb[j]*s**3/3+hh[j]*E(s);r2=hh[j]*tau*(s-x)
                for i in order:
                    if A[i,j]:
                        r0-=bb[i]*ss[i]
                        r1-=bb[i]*ss[i]**2
                        r2-=hh[i]
                A['D',j],A['E',j]=invtail(r0,r1)
                A['R',j]=r2-A['D',j]-A['E',j]
            A['D','R']=hR0;A['E','R']=hR1;A['E','D']=A_ED
            def adv(i,Z):return sum((A[i,j]*Z[j] for j in ss),L(0))
            ret=dict(fC=adv('C',Z6)-fC,fH=adv('H',Z6)-fH,
                     gH=adv('H',Z7)-gH-L(adj)*adv('C',Z7)/hc)
            def rd(j):
                s=ss[j]
                return sum((ga[i]*ss[i]*A[i,j] for i in ss),L(0))-ga[j]*s*s/4
            rH=rd('H')
            rc=(rd('C')-L0*(v-x))/pp(v)
            ri=(rd('I')-L0*(z-x))/pp(z)
            rr=(rR+rH*zh-L0*(t-x))/pp(t)
            ret.update(rCI=rc-ri,rIR=ri-rr)
            return ret
        gs=build(-1); effects=[build(i) for i in range(3)]
        return {j:[(col[j]-g)*T for col in effects]+[g*T] for j,g in gs.items()}
    return calc,guard

def det(M):
    a,b,c,d=M
    # expand along first two rows
    ans=L(0)
    for i,j in [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]:
        k,l=(x for x in range(4) if x not in (i,j))
        vi=(a[i]*b[j]-a[j]*b[i])*(c[k]*d[l]-c[l]*d[k])
        ans+=vi if (i+j)%2 else -vi
    return ans
def interpolate(grid,ys):
    res=[L(0)];f=[L(1)]
    for z,u in zip(grid,ys):
        c=(u-ev(res,z))/ev(f,z)
        if len(res)<len(f):res.extend([L(0)]*(len(f)-len(res)))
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
    grid=[z for z in range(2,70) if all(b*z+a for a,b in guard)][:27]
    assert len(grid)==27
    for o in orders:
        groups=list(combinations(('fC','fH','gH','rCI','rIR'),4))
        pts=25
        ds=[[] for _ in groups]
        for z in grid[:pts+2]:
            M=calc(L(z),o)
            for li,rows in zip(ds,groups):li.append(det([M[i] for i in rows]))
        # After clearing poles every row entry has degree at most six.
        # Use 25 exact points for a determinant and keep two further checks.
        ps=[interpolate(grid[:pts],g[:pts]) for g in ds]
        assert all(ev(poly,z)==g for poly,ls in zip(ps,ds)
                   for z,g in zip(grid[pts:pts+2],ls[pts:]))
        # Remove factors proven not to vanish at the true exterior.
        for j,poly in enumerate(ps):
            if not poly:continue
            for a,b in guard:
                if not b:assert a;continue
                rz=-a/b
                while (q:=divroot(poly,rz)) is not None:poly=q
            ps[j]=poly
        ps=[a for a in ps if a]
        assert len(ps)>=2,(perm,o)
        for ai in range(len(ps)):
            for bi in range(ai):
                a,b=ps[ai],ps[bi]
                while b:
                    a=list(a)
                    d=1/b[-1]
                    while len(a)>=len(b):
                        k=len(a)-len(b);c=a[-1]*d
                        for i,bb in enumerate(b):a[i+k]-=c*bb
                        while a and not a[-1]:a.pop()
                    a,b=b,a
                if len(a)==1:
                    a[0].inv()
                    print('PASS', ''.join(map(str,perm)),o, 'degrees',len(ps[ai])-1,len(ps[bi])-1,'pairs',ai,bi,flush=True)
                    break
            else:continue
            break
        else:raise AssertionError((perm,o,"no coprime pair"))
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
 for perm in reps[st:en]:run(perm,sys.argv[3:] or ['ICH','IHC','CIH','CHI','HIC','HCI'])
