"""Exact original C2=16 obstruction when the exterior is before the first score."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/
    "erk12-nineteen-protected-four-four-neutral-complementary-paired-p-sixteen-complete"))
from lobatto import K,roots,monic,J,ev,orbits
from polynomial import P0,degdrop

class BadGuard(Exception):
    def __init__(self,g,name):self.g=g;self.name=name

def invpoly(a,m):
    u,v=m,a; x,y=P0(0),P0(1)
    while v:
        q,r=u.div(v);u,v=v,r;x,y=y,x-q*y
    if u.degree()!=0:return None,u
    return x/u.c[0],None
class X:
    # Polynomial algebra over a guarded candidate slope; need not be a field.
    mod=P0(1)
    __slots__=('a',)
    def __init__(self,p=0):
        p=p.a if isinstance(p,X) else P0(p)
        self.a=p.div(X.mod)[1] if len(p)>=len(X.mod) else p
    def __add__(a,b):return X(a.a+X(b).a)
    __radd__=__add__
    def __neg__(a):return X(-a.a)
    def __sub__(a,b):return a+-X(b)
    def __rsub__(a,b):return X(b)+-a
    def __mul__(a,b):return X(a.a*X(b).a)
    __rmul__=__mul__
    def inverse(a,name='constant'):
        if len(a.a)==1:return X(1/a.a.c[0])
        rr,g=invpoly(a.a,X.mod)
        if rr is None:raise BadGuard(g,name)
        return X(rr)
    def __truediv__(a,b):return a*X(b).inverse()
    def __rtruediv__(a,b):return X(b)*a.inverse()
    def __pow__(a,n):
        s=X(1)
        for _ in range(n):s=s*a
        return s
    def __bool__(a):return bool(a.a)

def det(A):
    (a,b,c),(d,e,f),(g,h,i)=A
    return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
def solve3(A,b):
    d=det(A); inv=d.inverse('three actual suffix rows')
    return [det([[b[i] if k==j else x for k,x in enumerate(r)] for i,r in enumerate(A)])*inv for j in range(3)]

def run(perm,pen):
    a,q,c,f,d1=[roots[j] for j in perm]
    nd=[K(0),*roots,K(1)]; hon=dict(C=c,B=f,D=d1,H=q)
    s={j:1-i for j,i in hon.items()}|dict(R=1-q)
    def card(x,nd):
        p=monic(j for j in nd if j!=x);r=ev(p,x);return [i/r for i in p]
    basis={j:card(i,nd) for j,i in hon.items()}
    b={j:J(p,K(1)) for j,p in basis.items()}
    F=monic(nd[:-1]);Fa=monic(j for j in nd if j!=a and j!=1)
    G=lambda t:J(F,t)
    kt={j:(J(Fa,i)-G(i)*J(Fa,a)/G(a))/ev(Fa,a) for j,i in hon.items()}
    assert all(kt.values())
    last='H' if pen=='D' else 'D'
    x,y=s[last],s[pen];t=s['H'];D=s['D'];u=s['C'];v=s['B']
    MA=-kt['D']*ev(card(t,[t,u,v]),D)
    ratios={j:-kt['D']*ev(card(s[j],[t,u,v]),D)/kt[j] for j in 'CB'}
    assert MA and all(ratios.values())
    T=P0([0,1]);chi=1+2*T*((y-x)/x)
    av=v+T*(3*y-2*v)
    gv=(1-2*T+2*T*(1+T)*(y/x))*v-T*(2*T-1)*y
    hdnum=-b['D']*D*D
    hg=chi if pen=='D' else P0(1)
    cand=(b['B']*v*v)*av*hg+ratios['B']*hdnum*gv
    assert cand.degree()==2,(perm,pen,cand.degree())
    cand=degdrop(cand,[T,chi]) # tau and chi nonzero
    assert cand.degree()==2 and cand.gcd(2*T-1)==1,(perm,pen,cand, 'singular' )
    X.mod=cand
    tau=X(T);chi=1+2*tau*((y-x)/x)
    h={last:X(-b[last]*x*x),pen:X(-b[pen]*y*y)/chi}
    for j in 'CB':h[j]=h['D']*ratios[j]
    m=h['D']*MA;mu=h['H']*kt['H']/m;lam=1-mu
    (mu*lam).inverse('two-site decoder')
    bb={j:X(b[j])/h[j] for j in hon}|dict(R=X(0))
    ga={j:(bb[j]*v0*v0+1)/2 for j,v0 in s.items()}
    E=lambda v0:v0/3+tau*(2*y/(3*x)-1)*(v0-x)
    def qs(j):
        v0=s[j]
        return [ga[j],bb[j]*v0**3/3+E(v0),tau*(v0-x)]
    def col(j):return [bb[j]*s[j],bb[j]*s[j]**2,X(1)]
    cols={j:col(j) for j in s}
    Z={j:X(-ev(card(s[j],[u,v,D]),t)) for j in 'CBD'}|dict(H=mu,R=lam)
    # Honest scalar primitive, affine calibration at a,C. Input at I is zero.
    vals={j:Z[j]/h[j] for j in hon}
    cal=G(f)*(f-a)/(G(c)*(c-a))
    base=sum(vals[j]*(J(p,f)-G(f)*(J(p,a)*(f-c)/(G(a)*(a-c))+J(p,c)*(f-a)/(G(c)*(c-a)))) for j,p in basis.items())
    for left,right in [('C','R'),('R','C')]:
        def gates(e):
            A={(i,j):X(0) for i in s for j in s}
            A[last,pen]=-x*ga[pen]
            A[right,left]=X(e)
            # B=16 has only S,L as later contributors.
            g0,g1,g2=qs('B')
            A[pen,'B']=(g1-x*g0)/((y-x)*bb[pen]*y)
            A[last,'B']=(g0-bb[pen]*y*A[pen,'B'])/(bb[last]*x)
            assert not (A[pen,'B']+A[last,'B']-g2)
            matrix=[[cols[i][k] for i in ('B',pen,last)] for k in range(3)]
            for j in (right,left):
                rhs=[v0-sum(A[i,j]*cols[i][k] for i in (right,left)) for k,v0 in enumerate(qs(j))]
                for i,w in zip(('B',pen,last),solve3(matrix,rhs)):A[i,j]=w
            def vread(i):return sum(A[i,j]*Z[j] for j in Z)/h[i]
            forward=vread('B')-cal*vread('C')-base
            def r(j):
                return sum(ga[i]*s[i]*A[i,j] for i in s)-ga[j]*s[j]**2/4
            rr={i:r(i) for i in 'CBD'}|dict(H=lam*r('R')+mu*r('H'))
            reverse=rr['C']-sum(rr[i]*ev(card(s[i],[v,D,t]),u) for i in 'BDH')
            return forward,reverse
        f0,r0=gates(0)
        f1,r1=gates(1)
        minor=(f0*(r1-r0)-(f1-f0)*r0).a
        assert minor.degree()==1 and cand.gcd(minor)==1,(perm,pen,left+right)
        print('PASS',''.join(map(str,perm)),pen,left+right,'slope degree 2 minor degree 1 gcd 1',flush=True)

if __name__=='__main__':
    for perm in orbits():
        for pen in 'HD':run(perm,pen)
