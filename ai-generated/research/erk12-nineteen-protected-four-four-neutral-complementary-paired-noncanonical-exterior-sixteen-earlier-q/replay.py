"""The original exterior at 16, with interpeer cancellation and equal forward inputs."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/
    "erk12-nineteen-protected-four-four-neutral-complementary-paired-noncanonical-second-p-sixteen-one-raw-later"))
from exactbase import *
from polynomial import P0
from itertools import permutations
def gcd_poly(forms):
    ff=[]
    for q in forms:
        f=sat(q.n)
        if not f:continue
        cc=[{} for _ in range(f.degrees()[0]+1)]
        for (i,j,k),v in f.terms():
            assert j==0
            cc[i][k]=v
        ff.append(P0([K(fmpq_poly([r.get(j,0) for j in range(max(r)+1)])) if r else K(0) for r in cc]))
    g=reduce(lambda a,b:a.gcd(b),ff)
    return g.degree(),[q.degree() for q in ff]

def run(perm,order):
    clear();a,q,c,d,e=[roots[k] for k in perm];hon=dict(H=q,C=c,D=d,E=e)
    nd=[K(0),*roots,K(1)];ss={j:1-i for j,i in hon.items()}
    def card(i,nd):
        f=monic(j for j in nd if j!=i);return [v/ev(f,i) for v in f]
    L={j:card(i,nd) for j,i in hon.items()};b={j:J(p,K(1)) for j,p in L.items()}
    F=monic(nd[:-1]);Fa=monic(j for j in nd if j!=a and j!=1)
    Gf=lambda i:J(F,i)
    Kt={j:(J(Fa,i)-Gf(i)*J(Fa,a)/Gf(a))/ev(Fa,a) for j,i in hon.items()}
    s={j:Q(v) for j,v in ss.items()};u,t,y,x=[s[j] for j in 'CHDE']
    tau=Q(T);chi=1+2*tau*(y-x)/x;dl=1-2*tau+2*tau*(tau+1)*y/x
    z=tau*y*(2*tau-1)/dl
    E=lambda v:v/3+tau*(2*y/(3*x)-1)*(v-x)
    hd=-Q(b['D'])*y**2/chi;he=-Q(b['E'])*x**2
    h0=dict(D=hd,E=he)
    Mq=-sum(h0[j]*Q(Kt[j])*(s[j]-u)*(s[j]-z) for j in 'DE')/((t-u)*(t-z))
    hC=-sum(h0[j]*Q(Kt[j])*(s[j]-t)*(s[j]-z) for j in 'DE')/(Q(Kt['C'])*(u-t)*(u-z))
    hs=dict(C=hC,H=Mq/Q(Kt['H']),D=hd,E=he)
    s.update(R=t,I=z)
    def lag(i,r,mesh):
        v=Q(1)
        for k,a in mesh.items():
            if i!=k:v*=(r-a)/(mesh[i]-a)
        return v
    def sel(nodes):
        mesh={j:s[j] for j in nodes}
        return {j:-lag(j,t,mesh) if j in nodes else Q(int(j in 'HR')) for j in s}
    Z=sel('ICDE');Z1=sel('IDE')
    m6={j:Z[j]/hs[j] for j in hon};m7={j:Z1[j]/hs[j] for j in hon}
    def f6(j):
        i=hon[j];return hs[j]*sum(m6[k]*Q(J(p,i)-Gf(i)*J(p,a)/Gf(a)) for k,p in L.items())
    def f7(j,o):
        i=hon[j];c0=hon[o]
        return hs[j]*sum(m7[k]*Q(J(p,i)-Gf(i)*(J(p,a)*(i-c0)/(Gf(a)*(a-c0))+J(p,c0)*(i-a)/(Gf(c0)*(c0-a)))) for k,p in L.items())
    for guard in [tau,chi,dl,*(z-s[j] for j in 'CHDE'),Mq,hC]:en(guard.n)
    pure=[]
    if order in ('HCR','HRC','RHC'):
        # If R is first and H second, kA in K+hP3 vanishes on the four later
        # distinct off-K clocks C,I,D,E. Hence the R->H tap is zero.
        pure=[f6('H'),f6('C')-f7('C','H')]
    elif order=='CHR':
        pure=[f6('C'),f7('H','C')]
    if pure:
        gg,degs=gcd_poly(pure);assert gg==0
        print('PASS',''.join(map(str,perm)),order,'forward',degs,'gcd 1',flush=True);return
    assert order in ('RCH','CRH')
    A0={(i,j):Q(0) for i in s for j in s}
    if order=='RCH':
        A0['C','R']=f6('C')
        A0['H','R']=f7('H','C')+(hs['H']/hs['C'])*Q(Gf(q)*(q-a)/(Gf(c)*(c-a)))*A0['C','R']
    else:
        pure=[f6('C')]
        A0['H','R']=f7('H','C')
    A0['H','C']=(f6('H')-A0['H','R'])/Z['C']
    bb={j:Q(b[j])/hs[j] for j in hon}|dict(R=Q(0),I=Q(0))
    def trial(mu):
        mu=Q(mu);lam=1-mu
        h={j:Q(1) for j in s}|dict(H=mu,R=lam)
        ga={j:(h[j]+bb[j]*s[j]**2)/2 for j in s}
        A=dict(A0);A['E','D']=-x*ga['D'];w=Q(0)
        def weighted(i,j):
            return w if (order=='CRH' and (i,j)==('R','C')) else h[i]*A[i,j]
        def rebuild(j):
            v0=ga[j]-sum(bb[i]*s[i]*A[i,j] for i in order)
            v1=bb[j]*s[j]**3/3+h[j]*E(s[j])-sum(bb[i]*s[i]**2*A[i,j] for i in order)
            A['D',j]=(v1-x*v0)/((y-x)*bb['D']*y)
            A['E',j]=(v0-bb['D']*y*A['D',j])/(bb['E']*x)
            A['I',j]=h[j]*tau*(s[j]-x)-sum(weighted(i,j) for i in order)-A['D',j]-A['E',j]
        for j in 'IRCH':rebuild(j)
        assert not A['I','I']
        def rr(j,k):
            return sum((bb[i]*s[i]**2*A[i,j]+weighted(i,j))*s[i]**(k-1)/2 for i in s)-ga[j]*s[j]**k/(k+2)
        def ka(j):return A['H',j]-A['R',j]
        def mis(j,rf):
            return rf(j)+(rf('R') if j=='H' else 0)-sum(lag(i,s[j],dict(I=z,D=y,E=x))*rf(i) for i in 'IDE')
        def cub(rf):
            return sum(sgn*mis(j,rf)/((s[j]-z)*(s[j]-y)*(s[j]-x)) for j,sgn in [('C',1),('H',-1)])
        if order=='CRH':
            w=-2*mis('C',lambda j:rr(j,2))/(t-z)
            rebuild('C');assert not mis('C',lambda j:rr(j,2))
        return [mis('C',lambda j:rr(j,2)),mis('H',lambda j:rr(j,2)),cub(lambda j:rr(j,3))]+([cub(ka)] if order=='RCH' else [])
    v=trial(0);p=[f-g for f,g in zip(trial(1),v)]
    assert all(not (x-y-2*z) for x,y,z in zip(trial(2),v,p))
    forms=pure+[f for f,j in zip(v,p) if not j]+[v[i]*p[j]-p[i]*v[j] for i,j in combinations(range(len(v)),2)]
    gg,deg=gcd_poly(forms)
    assert gg==0
    print('PASS',''.join(map(str,perm)),order,'reflected',deg,'gcd 1',flush=True)
if __name__=='__main__':
    for pi in orbits()[:int(sys.argv[1]) if len(sys.argv)>1 else 15]:
        for order in permutations('RCH'):run(pi,''.join(order))
