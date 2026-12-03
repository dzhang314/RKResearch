"""Exact two-variable elimination for I-after-first-score chronologies."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/
    "erk12-nineteen-protected-four-four-neutral-complementary-paired-p-sixteen-complete"))
from lobatto import K,roots,monic,J,ev,orbits
from flint import fmpq_mpoly_ctx,nmod_poly
from math import prod,isqrt
from collections import Counter
from functools import lru_cache

ctx=fmpq_mpoly_ctx.get(('Z','U','w'),'lex')
Z,U,W=ctx.gens()
ONE=ctx.constant(1);ZERO=ctx.constant(0)
MIN=131769*W**8-1197900*W**6+3314190*W**4-2689500*W**2+30625
def rem(f):
    return f%MIN if f and f.degrees()[2]>=8 else f
@lru_cache(maxsize=8192)
def kc(a):
    return ctx.from_dict({(0,0,j):v for j,v in enumerate(a.w) if v})
def pol(f):
    if isinstance(f,K):return kc(f)
    if isinstance(f,int):return ctx.constant(f)
    return f
class Q:
    __slots__=('n','d')
    guards={}
    @staticmethod
    @lru_cache(maxsize=None)
    def power(j,k):return rem(Q.guards[j]**k)
    def __init__(self,n=0,d=None):
        if isinstance(n,Q):self.n=n.n;self.d=n.d;return
        self.n=rem(pol(n))
        self.d=Counter(d or {}) if self.n else Counter()
    @staticmethod
    def of(n,k):
        d=Counter([k] if isinstance(k,str) else k)
        return Q(n.n,n.d+d) if isinstance(n,Q) else Q(n,d)
    def __add__(a,b):
        b=Q(b)
        if not a:return b
        if not b:return a
        d=a.d|b.d
        return Q(a.num(d)+b.num(d),d)
    __radd__=__add__
    def __neg__(a):return Q(-a.n,a.d)
    def __sub__(a,b):return a+-Q(b)
    def __rsub__(a,b):return Q(b)+-a
    def __mul__(a,b):
        b=Q(b)
        return Q(a.n*b.n,a.d+b.d)
    __rmul__=__mul__
    def __truediv__(a,b):
        assert isinstance(b,(int,K)) and b
        return a*Q(K(1)/b)
    def __pow__(a,n):
        r=Q(1)
        for _ in range(n):r=r*a
        return r
    def __bool__(a):return bool(a.n)
    def num(a,d):
        assert not(a.d-d)
        n=a.n
        for k,e in (d-a.d).items():n=rem(n*Q.power(k,e))
        return n

def saturate(f,gs):
    if not f:return f
    for g in gs:
        while f and f.total_degree()>=g.total_degree()-(7 if g.degrees()[2] else 0):
            q,r=divmod(f,g)
            if rem(r):break
            f=rem(q)
            assert f
    return f

def coefs_z(p):
    ds=[{} for _ in range(p.degrees()[0]+1)]
    for (i,j,k),c in p.terms():ds[i][0,j,k]=c
    return [ctx.from_dict(f) for f in ds]

def res(a,b):
    assert a and b
    aa=coefs_z(a);bb=coefs_z(b)
    m,n=len(aa)-1,len(bb)-1
    M=[[ZERO]*(m+n) for _ in range(m+n)]
    for k in range(n):M[k][k:k+m+1]=aa
    for k in range(m):M[n+k][k:k+n+1]=bb
    @lru_cache(maxsize=None)
    def det(mask):
        k=mask.bit_count()
        if k==m+n:return ONE
        out=ZERO
        for j,c in enumerate(M[k]):
            if not c or mask>>j&1:continue
            v=rem(c*det(mask|1<<j))
            out=out-v if (mask>>(j+1)).bit_count()%2 else out+v
        return out
    return rem(det(0))

def modU(f,w,p):
    vals=[0]*(f.degrees()[1]+1)
    for (i,j,k),a in f.terms():
        assert i==0
        vals[j]=(vals[j]+int(a.numer())*pow(int(a.denom())%p,-1,p)*pow(w,k,p))%p
    return nmod_poly(vals,p)

@lru_cache(maxsize=None)
def witnesses():
    R=[]
    for p in [479,653,1373,2029,4051,8581]:
        assert all(p%i for i in range(2,isqrt(p)+1)) and 131769%p
        for w in range(p):
            if (131769*w**8-1197900*w**6+3314190*w**4-2689500*w*w+30625)%p==0:
                R.append((w,p))
    return R

def setup(perm,pen):
    a,q,c,f,d=[roots[j] for j in perm]
    hon=dict(C=c,B=f,D=d,H=q)
    s={j:1-i for j,i in hon.items()}
    nd=[K(0),*roots,K(1)]
    def card(i,nodes):
        f=monic(j for j in nodes if j!=i);k=ev(f,i);return [v/k for v in f]
    LL={j:card(i,nd) for j,i in hon.items()}
    JF=monic(nd[:-1]);Fa=monic(i for i in nd if i!=a and i!=1)
    G=lambda x:J(JF,x)
    b={j:J(v,K(1)) for j,v in LL.items()}
    kt={j:(J(Fa,i)-G(i)*J(Fa,a)/G(a))/ev(Fa,a) for j,i in hon.items()}
    ff={j:{i:J(p,site)-G(site)*J(p,a)/G(a) for i,p in LL.items()} for j,site in hon.items() if j in 'CB'}
    gg={i:J(p,f)-G(f)*(J(p,a)*(f-c)/(G(a)*(a-c))+J(p,c)*(f-a)/(G(c)*(c-a))) for i,p in LL.items()}
    cal=G(f)*(f-a)/(G(c)*(c-a))
    last='H' if pen=='D' else 'D';x,y=s[last],s[pen];D=s['D'];t=s['H'];u=s['C'];v=s['B']
    tau=K(-1) if pen=='H' else -x/(3*y-2*x)
    chi=1+2*tau*(y-x)/x
    h_fix={last:-b[last]*x*x,pen:-b[pen]*y*y/chi}
    hD=h_fix['D'];hH=h_fix['H']
    HC=-(U*kc((t-v)/(u-v)) + kc(kt['D']*(D-v)/(u-v)))*kc(1/kt['C'])
    HB=-(U*kc((t-u)/(v-u)) + kc(kt['D']*(D-u)/(v-u)))*kc(1/kt['B'])
    HCm=U+kc(kt['D']*(D-v)/(t-v));HBm=U+kc(kt['D']*(D-u)/(t-u))
    Q.power.cache_clear()
    Q.guards=dict(U=U,HC=HC,HB=HB,**{j:Z-kc(s[j]) for j in 'CBDH'})
    z=Q(Z);m=Q(U)
    L=Q.of(Z-kc(t),'D')/hD
    mu=L*(hH*kt['H'])*Q.of(1,'U')
    lam=1-mu
    h={j:Q(hfix) for j,hfix in h_fix.items()}
    h['C']=Q.of(HC*(kc(D)-Z)*kc(-hD),'C')
    h['B']=Q.of(HB*(kc(D)-Z)*kc(-hD),'B')
    invh={'C':Q.of(Z-kc(u),('HC','D'))/hD,'B':Q.of(Z-kc(v),('HB','D'))/hD,
          'D':Q(1/hD),'H':Q(1/hH)}
    def selector(group):
        r={j:Q.of((kc(t)-Z)*kc(ev(card(s[j],[s[k] for k in group]),t)),j) for j in group}
        r['I']=Q.of(-prod((t-s[j] for j in group),start=K(1)),tuple(group))
        r.update(R=lam,H=mu)
        for j in 'CBD':
            if j not in r:r[j]=Q(0)
        return r
    Z6=selector('CBD');Z7=selector('BD')
    def tr(f,Z):return sum(f[j]*Z[j]*invh[j] for j in hon)
    F6={j:tr(f,Z6)*h[j] for j,f in ff.items()};G7=tr(gg,Z7)*h['B']
    s0=s
    s={j:Q(p) for j,p in s0.items()}|dict(R=Q(t),I=z)
    E=lambda s:s/3+tau*(2*y/(3*x)-1)*(s-x)
    bb={j:b[j]*invh[j] for j in hon}|dict(I=Q(0),R=Q(0))
    ga={j:(bb[j]*w*w+1)/2 for j,w in s.items()}
    assert all(not bb[j].d for j in 'HD')
    inv6I=Q(prod((Z-kc(s0[j]) for j in 'CBD'),start=ONE)*kc(-1/prod((t-s0[j] for j in 'CBD'),start=K(1))))
    inv7I=Q(prod((Z-kc(s0[j]) for j in 'BD'),start=ONE)*kc(-1/prod((t-s0[j] for j in 'BD'),start=K(1))))
    inv6C=Q.of(kc(u)-Z,'H')/ev(card(u,[u,v,D]),t)
    # The ordinary suffix solve uses the two literal constant normalized weights.
    bp=b[pen]/h_fix[pen];bl=b[last]/h_fix[last]
    def trial(order):
        A={(i,j):Q(0) for i in s for j in s}
        A[last,pen]=-x*ga[pen]
        before=order=='ICB'
        if before:A['C','I']=F6['C']*inv6I
        A['B','I']=(G7+(h['B']*cal*A['C','I']*Z7['I']*invh['C'] if before else 0))*inv7I
        A['B','C']=(F6['B']-Z6['I']*A['B','I'])*inv6C
        def suffix(j):
            u=s[j]
            h0=ga[j]-sum(bb[i]*s[i]*A[i,j] for i in 'ICB')
            h1=bb[j]*u**3/3+E(u)-sum(bb[i]*s[i]**2*A[i,j] for i in 'ICB')
            h2=tau*(u-x)-sum(A[i,j] for i in 'ICB')
            A[pen,j]=(h1-x*h0)/((y-x)*bp*y)
            A[last,j]=(h0-bp*y*A[pen,j])/(bl*x)
            A['R',j]=h2-A[pen,j]-A[last,j]
        for j in 'RCBI':suffix(j)
        assert not A['R','R']
        def rr(j,k):return sum(ga[i]*s[i]**(k-1)*A[i,j] for i in s)-ga[j]*s[j]**k/(k+2)
        def miss(j,k):
            u=s[j]
            lp=Q.of(-(u-z)*(u-t)/(D-t),'D')
            lq=Q.of(-(u-z)*(u-D)/(t-D),'H')
            li=Q.of((u-t)*(u-D),('D','H'))
            r2t=lam*rr('R',k)+mu*rr('H',k)
            return rr(j,k)-lp*rr('D',k)-lq*r2t-li*rr('I',k)
        if not before:
            A['I','C']=-2*miss('C',2)*Q.of(1,'H')
            suffix('C')
            assert not miss('C',2)
        f1=miss('C',2) if before else F6['C']
        f2=miss('B',2)
        f3=Q.of(-miss('C',3)/((u-D)*(u-t)),'C')-Q.of(-miss('B',3)/((v-D)*(v-t)),'B')
        return [saturate(r.n,[U,HCm,HBm]+[Q.guards[j] for j in "CBDH"]) for r in (f1,f2,f3)]
    for order in ('ICB','CIB'):
        fs=trial(order)
        assert all(fs),(perm,pen,order,'zero gate')
        g1=res(fs[0],fs[1]) if order=='ICB' else fs[0]
        g2=res(fs[1],fs[2])
        g1,g2=[saturate(g,[U,HCm,HBm]) for g in (g1,g2)]
        assert g1 and g2 and g1.degrees()[0]==0 and g2.degrees()[0]==0
        for wp,p in witnesses():
            try:a,b=[modU(g,wp,p) for g in (g1,g2)]
            except ValueError:continue
            if a.degree()!=g1.degrees()[1] or b.degree()!=g2.degrees()[1]:continue
            if a.gcd(b).degree()==0:
                print('PASS',''.join(map(str,perm)),pen,order,[tuple(r.degrees())[:2] for r in fs],
                      a.degree(),b.degree(),'good place',wp,p,flush=True)
                break
        else:raise AssertionError((perm,pen,order,'no unit gcd witness',g1.degrees(),g2.degrees()))
    Q.power.cache_clear()

if __name__=='__main__':
    import sys
    i=int(sys.argv[1]) if len(sys.argv)>1 else 0
    j=int(sys.argv[2]) if len(sys.argv)>2 else len(orbits())
    for pi in orbits()[i:j]:
        for pen in 'HD':
            setup(pi,pen)
