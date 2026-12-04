"""The original R16 quadratic and two surviving equations in the exterior clock."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/
    "erk12-nineteen-protected-four-four-neutral-complementary-paired-noncanonical-second-p-sixteen-one-raw-later"))
from exactbase import *
from itertools import permutations
from polynomial import P0

sys.path.insert(0,str(Path(__file__).resolve().parent.parent/
    "erk12-nineteen-protected-four-four-neutral-complementary-paired-noncanonical-final-q-complete"))
from both_raws import places,at
def mpoly(f):
    cc=[{} for _ in range(f.degrees()[1]+1)]
    for (i,j,k),v in f.terms():
        assert i==0;cc[j][k]=v
    return P0([K(fmpq_poly([a.get(i,0) for i in range(max(a)+1)])) if a else K(0) for a in cc])
def run(perm,order):
    clear()
    a,q,c,d,e=[roots[i] for i in perm];hon=dict(H=q,C=c,D=d,E=e)
    sk={j:1-v for j,v in hon.items()}|dict(R=1-q);u=sk['C'];t=sk['H'];y=sk['D'];x=sk['E']
    nd=[K(0),*roots,K(1)]
    def card(i,n):
        f=monic(k for k in n if k!=i);return [v/ev(f,i) for v in f]
    L={j:card(i,nd) for j,i in hon.items()};b={j:J(p,K(1)) for j,p in L.items()}
    F=monic(nd[:-1]);Fa=monic(i for i in nd if i!=a and i!=1);Gf=lambda i:J(F,i)
    kt={j:(J(Fa,i)-Gf(i)*J(Fa,a)/Gf(a))/ev(Fa,a) for j,i in hon.items()}
    p0=rem((1-2*M+2*M*(M+1)*sp(y/x))*sp(t)-M*(2*M-1)*sp(y))
    assert p0.degrees()[1]==2
    p0=rem(p0*sp(1/lead(p0)[1]))
    tau=Q(M);chi=1+2*tau*Q((y-x)/x)
    hd=-Q(b['D']*y**2)/chi;he=Q(-b['E']*x*x)
    eta=hd*Q(kt['D']*(y-u)*(y-t))+he*Q(kt['E']*(x-u)*(x-t))
    assert mpoly(p0).gcd(mpoly(eta.n)).degree()==0 # no reduction or projection through any forbidden I<a factor
    s={j:Q(sp(i)) for j,i in sk.items()}|dict(I=Q(T));z=s['I']
    u,t,y,x=(s[j] for j in 'CHDE')
    E=lambda v:v/3+tau*(2*y/(3*x)-1)*(v-x)
    Mq=-(hd*Q(kt['D'])*(y-u)*(y-z)+he*Q(kt['E'])*(x-u)*(x-z))/((t-u)*(t-z))
    hC=-(hd*Q(kt['D'])*(y-t)*(y-z)+he*Q(kt['E'])*(x-t)*(x-z))/((u-t)*(u-z)*Q(kt['C']))
    hs=dict(D=hd,E=he,C=hC,H=Mq/Q(kt['H']))
    for guard in [Mq,hC,tau,chi,*[z-s[i] for i in 'CHDE']]:en(guard.n)
    def lag(i,r,mesh):
        v=Q(1)
        for k,w in mesh.items():
            if i!=k:v*=(r-w)/(mesh[i]-w)
        return v
    def sel(nodes):
        mesh={j:s[j] for j in nodes}
        return {j:-lag(j,t,mesh) if j in nodes else Q(1 if j=='H' else 0) for j in s}
    Z=sel('ICDE');Z0=sel('CDE')
    mo={j:Z[j]/hs[j] for j in hon};mo0={j:Z0[j]/hs[j] for j in hon}
    def f6(j):
        i=hon[j];return hs[j]*sum(mo[k]*Q(J(p,i)-Gf(i)*J(p,a)/Gf(a)) for k,p in L.items())
    lo,hi=[j for j in order if j!='I'];o=hon[lo]
    def f7(j):
        i=hon[j]
        return hs[j]*sum(mo0[k]*Q(J(p,i)-Gf(i)*(J(p,a)*(i-o)/(Gf(a)*(a-o))+J(p,o)*(i-a)/(Gf(o)*(o-a)))) for k,p in L.items())
    A0={(i,j):Q(0) for i in s for j in s}
    A0[hi,lo]=f7(hi)/Z0[lo]
    before=order[0]=='I';late=order[-1]=='I'
    pure=[]
    if before:A0[lo,'I']=f6(lo)/Z['I']
    else:pure.append(f6(lo))
    if not late:A0[hi,'I']=(f6(hi)-A0[hi,lo]*Z[lo])/Z['I']
    else:pure.append(f6(hi)-A0[hi,lo]*Z[lo])
    def grades(g):
        assert len(g)==2
        fs=[rem(sat(f.n)%p0) for f in g]
        assert all(fs)
        for w0,pr in places():
            try:f0,f1,m0=(at(f,w0,pr) for f in [*fs,p0])
            except ValueError:continue
            if f0.degrees()[0]!=fs[0].degrees()[0] or f1.degrees()[0]!=fs[1].degrees()[0] or m0.degrees()[1]!=2:continue
            if m0.gcd(f0.resultant(f1,'T')).total_degree()==0:
                print('PASS',''.join(map(str,perm)),order,'slope quadratic; z degrees',fs[0].degrees()[0],fs[1].degrees()[0],'unit resultant at',w0,'mod',pr,flush=True);return
        raise AssertionError((perm,order,'no place'))
    if late:
        grades(pure);return
    bb={j:Q(b[j])/hs[j] for j in hon}|dict(R=Q(0),I=Q(0))
    def trial(mu):
        mu=Q(mu);lam=1-mu
        h={j:Q(1) for j in s}|dict(H=mu)
        ga={j:(bb[j]*s[j]**2+h[j])/2 for j in s}
        A=dict(A0)
        A['E','D']=-x*ga['D']
        A['D','R']=(E(t)-x/2)/((y-x)*bb['D']*y)
        A['E','R']=(Q(1)/2-bb['D']*y*A['D','R'])/(bb['E']*x)
        assert not rem((A['D','R']+A['E','R']-tau*(t-x)).n%p0)
        def rebuild(j):
            v0=ga[j]-sum(bb[i]*s[i]*A[i,j] for i in order)
            v1=bb[j]*s[j]**3/3+h[j]*E(s[j])-sum(bb[i]*s[i]**2*A[i,j] for i in order)
            A['D',j]=(v1-x*v0)/((y-x)*bb['D']*y)
            A['E',j]=(v0-bb['D']*y*A['D',j])/(bb['E']*x)
            A['R',j]=h[j]*Q(tau)*(s[j]-x)-sum(h[i]*A[i,j] for i in order)-A['D',j]-A['E',j]
        for j in order:rebuild(j)
        def rr(j,k):
            return sum(ga[i]*s[i]**(k-1)*A[i,j] for i in s)-ga[j]*s[j]**k/(k+2)
        def mis(j,rf):
            r0=rf(j)+(lam*rf('R') if j=='H' else 0)
            return r0-sum(lag(i,s[j],dict(I=z,D=y,E=x))*rf(i) for i in 'IDE')
        if not before:
            A['I',lo]=-2*mis(lo,lambda j:rr(j,2))/(z-t)
            rebuild(lo);assert not mis(lo,lambda j:rr(j,2))
        return [mis(j,lambda i:rr(i,2)) for j in ('CH' if before else [hi])]
    at0=trial(0);slope=[v-w for v,w in zip(trial(1),at0)]
    assert all(not (v-w-2*d) for v,w,d in zip(trial(2),at0,slope))
    # The actual R-column has been imposed. Its monic slope quadratic kills
    # every remaining split coefficient; passing to this quotient is essential.
    assert all(not rem(d.n%p0) for d in slope)
    grades(pure+at0)
if __name__=='__main__':
    for p in orbits()[int(sys.argv[1]) if len(sys.argv)>1 else 0:int(sys.argv[2]) if len(sys.argv)>2 else 15]:
        for s in permutations('CHI'):run(p,''.join(s))
