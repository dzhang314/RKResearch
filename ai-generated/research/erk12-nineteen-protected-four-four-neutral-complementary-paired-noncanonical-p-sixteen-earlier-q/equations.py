"""Actual suffix, first-score constraints, and affine rows in the three internal taps."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/
    "erk12-nineteen-protected-four-four-neutral-complementary-paired-noncanonical-second-p-sixteen-one-raw-later"))
from exactbase import *
from itertools import permutations
def upoly(f):
    from polynomial import P0
    cc=[{} for _ in range(f.degrees()[0]+1)]
    for (i,j,k),v in f.terms():
        assert j==0;cc[i][k]=v
    return P0([K(fmpq_poly([r.get(i,0) for i in range(max(r)+1)])) if r else K(0) for r in cc])

def model(perm,order):
    clear();a,q,c,d,e=[roots[k] for k in perm];hon=dict(H=q,C=c,D=d,E=e)
    nd=[K(0),*roots,K(1)];sk={j:1-i for j,i in hon.items()}
    def card(i,nd):
        f=monic(k for k in nd if k!=i);return [v/ev(f,i) for v in f]
    L={j:card(i,nd) for j,i in hon.items()};b={j:J(p,K(1)) for j,p in L.items()}
    F=monic(nd[:-1]);Fa=monic(i for i in nd if i!=a and i!=1)
    Gf=lambda i:J(F,i)
    Kt={j:(J(Fa,i)-Gf(i)*J(Fa,a)/Gf(a))/ev(Fa,a) for j,i in hon.items()}
    s={j:Q(k) for j,k in sk.items()};t,u,y,x=[s[j] for j in 'HCDE']
    tau=Q(T);mu=Q(M);lam=1-mu
    chi=1+2*tau*(y-x)/x
    av=(1-2*tau)*u+3*tau*y;gv=(1-2*tau+2*tau*(tau+1)*y/x)*u-tau*(2*tau-1)*y
    h=dict(C=-Q(b['C'])*u**2*av/gv,D=-Q(b['D'])*y**2/chi,E=-Q(b['E'])*x**2)
    den=sum(h[j]*Q(Kt[j])*(s[j]-t) for j in 'CDE')
    n=sum(h[j]*Q(Kt[j])*(s[j]-t)*s[j] for j in 'CDE')
    # Both n=den=0 is excluded separately, before dividing by den.
    aa,bb=map(upoly,(den.n,n.n))
    pre=aa.gcd(bb)
    # At this point only nonzero chi and G are denominators, neither D0 nor tau-1/2.
    assert pre.degree()==0 and bb(K(1)/2) and upoly(chi.n)(K(1)/2) and upoly(gv.n)(K(1)/2)
    if not order:return aa.degree(),bb.degree()
    z=n/den
    m=-sum(h[j]*Q(Kt[j])*(s[j]-z) for j in 'CDE')/(t-z)
    h['H']=m/Q(Kt['H']);s.update(R=t,I=z)
    for g in [tau,2*tau-1,mu,lam,chi,av,gv,den,m,*[z-s[j] for j in 'HCDE']]:en(g.n)
    bb={j:Q(b[j])/h[j] for j in hon}|dict(I=Q(0),R=Q(0))
    hp={j:Q(1) for j in s}|dict(R=lam,H=mu)
    ga={j:(bb[j]*s[j]**2+hp[j])/2 for j in s}
    E=lambda v:v/3+tau*(2*y/(3*x)-1)*(v-x)
    def lag(i,r,mesh):
        n=Q(1)
        for k,w in mesh.items():
            if i!=k:n*=(r-w)/(mesh[i]-w)
        return n
    def sel(tags):
        ms={j:s[j] for j in tags}
        return {j:-lag(j,t,ms) if j in ms else Q(int(j in 'RH')) for j in s}
    Z=sel('ICDE');Z1=sel('CDE')
    m6={j:Z[j]/h[j] for j in hon};m7={j:Z1[j]/h[j] for j in hon}
    f6={j:h[j]*sum(m6[k]*Q(J(p,i)-Gf(i)*J(p,a)/Gf(a)) for k,p in L.items()) for j,i in hon.items()}
    gf={j:h[j]*sum(m7[k]*Q(J(p,i)-Gf(i)*(J(p,a)*(i-q)/(Gf(a)*(a-q))+J(p,q)*(i-a)/(Gf(q)*(q-a)))) for k,p in L.items()) for j,i in hon.items() if j!='H'}
    cal={j:h[j]*Q(Gf(i)*(i-a)/(Gf(q)*(q-a)))/h['H'] for j,i in hon.items() if j!='H'}
    cols={j:[bb[j]*s[j],bb[j]*s[j]**2,hp[j]] for j in s}
    mat=[[cols[j][k] for j in 'CDE'] for k in range(3)]
    def det(A):
        (a,b,c),(d,e,f),(g,h,i)=A
        return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
    inv=[[((mat[(j+1)%3][(i+1)%3]*mat[(j+2)%3][(i+2)%3]-mat[(j+1)%3][(i+2)%3]*mat[(j+2)%3][(i+1)%3]))/det(mat) for j in range(3)] for i in range(3)]
    assert all(not (sum(mat[i][j]*inv[j][k] for j in range(3))-int(i==k)) for i in range(3) for k in range(3))
    A0={(i,j):Q(0) for i in s for j in s}
    A0['E','D']=-x*ga['D']
    def rhs(j):return [ga[j],bb[j]*s[j]**3/3+hp[j]*E(s[j]),hp[j]*tau*(s[j]-x)]
    f0,f1,f2=rhs('C')
    A0['D','C']=(f1-x*f0)/((y-x)*bb['D']*y)
    A0['E','C']=(f0-bb['D']*y*A0['D','C'])/(bb['E']*x)
    assert not A0['D','C']+A0['E','C']-f2
    ed=[(order[i],order[j]) for i in range(3) for j in range(i)]
    # Two peers first: kA vanishes on four subsequent off-K clocks I,C,D,E,
    # and at its own last K site, hence the single interpeer tap is zero.
    if order[-1]=='I':ed=[ij for ij in ed if set(ij)!=set('HR')]
    def read(vals):
        A=dict(A0)
        for ij,v in zip(ed,vals):A[ij]=v
        for j in order:
            rr=[w-sum(cols[i][k]*A[i,j] for i in order) for k,w in enumerate(rhs(j))]
            for i,r in zip('CDE',inv):A[i,j]=sum(n*w for n,w in zip(r,rr))
        def adv(j,Z):return sum(A[j,i]*Z[i] for i in s)
        def rr(j,k):return sum(ga[i]*s[i]**(k-1)*A[i,j] for i in s)-ga[j]*s[j]**k/(k+2)
        def ka(j):return A['H',j]-A['R',j]
        def mis(j,rf):
            return rf(j)+(rf('R') if j=='H' else 0)-sum(lag(i,s[j],dict(I=z,D=y,E=x))*rf(i) for i in 'IDE')
        def cub(rf):return sum(sgn*mis(j,rf)/((s[j]-z)*(s[j]-x)*(s[j]-y)) for j,sgn in [('C',1),('H',-1)])
        res={str(6)+j:adv(j,Z)-f6[j] for j in 'HCDE'}
        res|={str(7)+j:adv(j,Z1)-cal[j]*adv('H',Z1)-gf[j] for j in 'CDE'}
        res|={str(2)+j:mis(j,lambda i:rr(i,2)) for j in 'CH'}
        res['3_']=cub(lambda i:rr(i,3));res['k_']=cub(ka)
        return res
    v0=read([Q(0)]*len(ed));cols0=[]
    for k in range(len(ed)):
        e=[Q(0)]*len(ed);e[k]=Q(1);v1=read(e);cols0.append({j:v1[j]-v0[j] for j in v0})
    return {j:[c[j] for c in cols0]+[v0[j]] for j in v0},pre
