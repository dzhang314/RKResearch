"""Exact I-before-first-score fourth fixed-clock second-residual obstruction."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/
    "erk12-nineteen-protected-four-four-neutral-complementary-paired-p-sixteen-complete"))
from lobatto import K,roots,monic,J,ev,orbits
from polynomial import P0,R,degdrop

def setup(perm,pen):
    a,q,c,f,d=[roots[j] for j in perm]
    hon=dict(A=a,H=q,C=c,B=f,D=d)
    s={j:1-i for j,i in hon.items()}
    nodes=[K(0),*roots,K(1)]
    def card(i,nd):
        f=monic(j for j in nd if j!=i);v=ev(f,i)
        return [u/v for u in f]
    basis={j:card(i,nodes) for j,i in hon.items() if j!='A'}
    b={j:J(card(i,nodes),K(1)) for j,i in hon.items()}
    F=monic(nodes[:-1]);Fa=monic(i for i in nodes if i!=a and i!=1)
    def G(i):return J(F,i)
    Ktap={j:(J(Fa,i)-G(i)*J(Fa,a)/G(a))/ev(Fa,a) for j,i in hon.items() if j!='A'}
    assert all(Ktap.values())
    L='H' if pen=='D' else 'D';x,y=s[L],s[pen];t=s['H'];D=s['D'];u=s['C'];v=s['B']
    tau=K(-1) if pen=='H' else -x/(3*y-2*x)
    chi=1+2*tau*(y-x)/x
    h={L:-b[L]*x*x,pen:-b[pen]*y*y/chi}
    M=-h['D']*Ktap['D']*ev(card(t,[u,v,t]),D)
    for j in 'CB':
        h[j]=-h['D']*Ktap['D']*ev(card(s[j],[u,v,t]),D)/Ktap[j]
    lam=1-h['H']*Ktap['H']/M;mu=1-lam
    assert M and lam and mu and all(h.values())
    ff={j:{i:J(p,hon[j])-G(hon[j])*J(p,a)/G(a) for i,p in basis.items()} for j in 'CB'}
    f0={j:G(hon[j])/G(a) for j in 'CB'}
    gg={i:J(p,f)-G(f)*(J(p,a)*(f-c)/(G(a)*(a-c))+J(p,c)*(f-a)/(G(c)*(c-a))) for i,p in basis.items()}
    g0=G(f)*(f-c)/(G(a)*(a-c));g1=G(f)*(f-a)/(G(c)*(c-a))
    # The observed advance at a is generally nonzero, but its two terms
    # cancel in the genuine C2 <- C1 tap.
    assert f0['B']==g0+g1*f0['C']
    Z=P0([0,1]);z=R(Z)
    R.pp.cache_clear()
    R.factors={j:Z-s[j] for j in 'CBDH'}
    ss={j:R(s[j]) for j in 'CBDH'}|dict(R=R(t))
    E=lambda f:f/3+tau*(2*y/(3*x)-1)*(f-x)
    def sel(group):
        # For fixed compensator j: -(t-z)/(s_j-z) times the fixed cardinal.
        d={j:R.of((t-Z)*ev(card(s[j],[s[i] for i in group]),t),j) for j in group}
        d.update(H=R(mu))
        for j in 'CBD':
            if j not in d:d[j]=R(0)
        return d
    Z6=sel('CBD');Z7=sel('BD')
    def tr(row,Z):return sum(row[j]*Z[j]/h[j] for j in 'CBDH')
    F6={j:tr(row,Z6) for j,row in ff.items()};G7=tr(gg,Z7)
    Zratio=R.of(t-u,'C')
    c0=ev(card(u,[u,v,D]),t)
    inv6C=R.of(-(Z-u)/c0,'H')
    b0={j:b[j]/h[j] for j in 'CBDH'}|dict(R=K(0))
    ga={j:(b0[j]*s[j]**2+1)/2 if j!='R' else K(1)/2 for j in ss}
    A={(i,j):R(0) for i in ss for j in ss}
    A['B','C']=h['B']*(F6['B']-g1*F6['C']-Zratio*G7)*inv6C
    A[L,pen]=R(-x*ga[pen])
    for j in 'RCB':
        r=ss[j]
        v0=ga[j]-sum(b0[i]*ss[i]*A[i,j] for i in 'CB')
        v1=b0[j]*r**3/3+E(r)-sum(b0[i]*ss[i]**2*A[i,j] for i in 'CB')
        v2=tau*(r-x)-sum(A[i,j] for i in 'CB')
        A[pen,j]=(v1-x*v0)/((y-x)*b0[pen]*y)
        A[L,j]=(v0-b0[pen]*y*A[pen,j])/(b0[L]*x)
        A['R',j]=v2-A[pen,j]-A[L,j]
    assert not A['R','R']
    def rd(j):
        return sum(ga[i]*ss[i]*A[i,j] for i in ss)-ga[j]*ss[j]**2/4
    vals={'D':rd('D'),'C':rd('C'),'H':lam*rd('R')+mu*rd('H')}
    plain=rd('B')-sum(y*ev(card(s[i],[D,u,t]),v) for i,y in vals.items())
    p=degdrop(plain.n,list(R.factors.values()))
    assert p.degree()==0 and p
    R.pp.cache_clear()
    return p

if __name__=='__main__':
    for perm in orbits():
        for pen in 'HD':
            p=setup(perm,pen)
            print('PASS',''.join(map(str,perm)),pen,'nonzero constant',flush=True)
