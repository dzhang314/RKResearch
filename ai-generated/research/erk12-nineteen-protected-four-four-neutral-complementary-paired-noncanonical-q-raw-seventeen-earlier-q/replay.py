"""Original noncanonical q-raw at 17, with the exterior clock left symbolic."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/
    "erk12-nineteen-protected-four-four-neutral-complementary-paired-noncanonical-second-p-sixteen-one-raw-later"))
from exactbase import *
from itertools import permutations
from polynomial import P0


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
    tau=-x/(2*(t-x)); chi=1+2*tau*(y-x)/x
    assert chi
    hd=b['D']*y**2*(2*y-3*x)/(x*chi);he=-b['E']*x*x
    eta=hd*kt['D']*(y-u)*(y-t)+he*kt['E']*(x-u)*(x-t)
    assert eta # hence A_{I,a} != 0 and a=12
    s={j:Q(sp(i)) for j,i in sk.items()}|dict(I=Q(T));z=s['I']
    u,t,y,x=(s[j] for j in 'CHDE')
    E=lambda v:x/3-Q(sp(tau))*(v-x)/3
    assert not (E(t)-x/2)
    Mq=-(Q(hd*kt['D'])*(y-u)*(y-z)+Q(he*kt['E'])*(x-u)*(x-z))/((t-u)*(t-z))
    hC=-(Q(hd*kt['D'])*(y-t)*(y-z)+Q(he*kt['E'])*(x-t)*(x-z))/((u-t)*(u-z)*Q(kt['C']))
    hs=dict(D=Q(hd),E=Q(he),C=hC,H=Mq/Q(kt['H']))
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
        forms=[sat(f.n) if isinstance(f,Q) else sat(f) for f in g]
        fs=[f for f in forms if f]
        def un(f):
            cs=[{} for _ in range(f.degrees()[0]+1)]
            for (i,j,k),v in f.terms():
                assert j==0;cs[i][k]=v
            return P0([K(fmpq_poly([cc.get(i,0) for i in range(max(cc)+1)])) if cc else K(0) for cc in cs])
        pols=[un(f) for f in fs]
        gg=reduce(lambda a,b:a.gcd(b),pols)
        return gg.degree(),[g.degree() for g in pols]
    if late:
        deg,degs=grades(pure)
        assert not deg
        print('PASS',''.join(map(str,perm)),order,'forward degrees',degs,'gcd 1',flush=True);return
    bb={j:Q(b[j])/hs[j] for j in hon}|dict(R=Q(0),I=Q(0))
    def trial(mu):
        mu=Q(mu);lam=1-mu
        h={j:Q(1) for j in s}|dict(H=mu)
        ga={j:(bb[j]*s[j]**2+h[j])/2 for j in s}
        A=dict(A0)
        A['E','R']=-x/2
        A['E','D']=-x*ga['D']
        A['R','D']=Q(tau)*(y-x)-A['E','D']
        def rebuild(j):
            v0=ga[j]-sum(bb[i]*s[i]*A[i,j] for i in order)
            v1=bb[j]*s[j]**3/3+h[j]*E(s[j])-sum(bb[i]*s[i]**2*A[i,j] for i in order)
            A['D',j]=(v1-x*v0)/((y-x)*bb['D']*y)
            A['E',j]=(v0-bb['D']*y*A['D',j])/(bb['E']*x)
            A['R',j]=h[j]*Q(tau)*(s[j]-x)-sum(h[i]*A[i,j] for i in order)-A['D',j]-A['E',j]
        for j in order:rebuild(j)
        def rr(j,k):
            return sum(ga[i]*s[i]**(k-1)*A[i,j] for i in s)-ga[j]*s[j]**k/(k+2)
        def kr(j):return lam*A['H',j]-A['R',j]
        def mis(j,rf):
            r0=rf(j)+(lam*rf('R') if j=='H' else 0)
            return r0-sum(lag(i,s[j],dict(I=z,D=y,E=x))*rf(i) for i in 'IDE')
        if not before:
            A['I',lo]=-2*mis(lo,lambda j:rr(j,2))/(z-t)
            rebuild(lo);assert not mis(lo,lambda j:rr(j,2))
        def cub(rf):
            return sum(sgn*mis(j,rf)/((s[j]-z)*(s[j]-x)*(s[j]-y)) for j,sgn in [('C',1),('H',-1)])
        def adv(j,V):
            return sum(A[j,i]*(V[i] if i!='R' else lam) for i in s)
        return [adv(j,Z)-f6(j) for j in 'DE']+[adv(j,Z0)-f7(j) for j in 'DE']+[
            mis('C',lambda j:rr(j,2)),mis('H',lambda j:rr(j,2)),cub(lambda j:rr(j,3)),cub(kr)]
    a0=trial(0);a1=[y-x for y,x in zip(trial(1),a0)]
    assert all(not (x-y-2*z) for x,y,z in zip(trial(2),a0,a1))
    # A vanishing slope is itself a pure gate; otherwise take the necessary
    # two-column consistency minors. No slope is divided out.
    gates=pure+[v for v,c in zip(a0,a1) if not c]+[a0[i]*a1[j]-a1[i]*a0[j] for i,j in combinations(range(len(a0)),2) if a1[i] or a1[j]]
    deg,degs=grades(gates);assert not deg
    print('PASS',''.join(map(str,perm)),order,'nonzero degrees',degs,'gcd 1',flush=True)

if __name__=='__main__':
    for p in orbits()[0:int(sys.argv[1]) if len(sys.argv)>1 else 15]:
        for s in permutations('CHI'):run(p,''.join(s))
