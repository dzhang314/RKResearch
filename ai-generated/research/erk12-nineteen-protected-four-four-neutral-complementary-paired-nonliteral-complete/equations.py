"""The normalized three adjoints and seven honest/comparison equations."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/
    "erk12-nineteen-protected-four-four-neutral-complementary-paired-noncanonical-second-p-sixteen-one-raw-later"))
from exactbase import *
from itertools import permutations
def model(pi,order):
    clear();a,q,c,d,e=[roots[k] for k in pi];hon=dict(H=q,C=c,D=d,E=e)
    s={j:Q(1-i) for j,i in hon.items()};t,u,y,x=[s[j] for j in 'HCDE']
    nd=[K(0),*roots,K(1)]
    def card(i,nd):
        f=monic(k for k in nd if k!=i);return [v/ev(f,i) for v in f]
    L={j:card(i,nd) for j,i in hon.items()};b={j:J(p,K(1)) for j,p in L.items()}
    F=monic(nd[:-1]);Fa=monic(i for i in nd if i!=a and i!=1);Gf=lambda i:J(F,i)
    kt={j:Q((J(Fa,i)-Gf(i)*J(Fa,a)/Gf(a))/ev(Fa,a)) for j,i in hon.items()}
    tau=Q(T);U=Q(M)
    chi=1+2*tau*(y-x)/x;av=(1-2*tau)*t+3*tau*y;gv=(1-2*tau+2*tau*(tau+1)*y/x)*t-tau*(2*tau-1)*y
    h=dict(H=-Q(b['H'])*t**2*av/gv,D=-Q(b['D'])*y**2/chi,E=-Q(b['E'])*x**2)
    hc=-(U*(t-x)+kt['D']*(y-x))/(kt['C']*(u-x));he=-(U*(t-u)+kt['D']*(y-u))/(kt['E']*(x-u))
    ratio=h['E']/h['D'];z=(ratio*x-he*y)/(ratio-he)
    m=U*h['D']*(y-z)/(t-z);h['C']=hc*h['D']*(y-z)/(u-z)
    mu=h['H']*kt['H']/m;lam=1-mu
    s.update(R=t,I=z)
    for g in [tau,U,2*tau-1,mu,lam,chi,av,gv,hc,he,ratio-he,*[z-s[j] for j in hon]]:en(g.n)
    bb={j:Q(b[j])/h[j] for j in hon}|dict(I=Q(0),R=Q(0))
    ga={j:(bb[j]*s[j]**2+1)/2 for j in s}
    E=lambda v:v/3+tau*(2*y/(3*x)-1)*(v-x)
    def lag(i,r,mesh):
        v=Q(1)
        for k,w in mesh.items():
            if k!=i:v*=(r-w)/(mesh[i]-w)
        return v
    def sel(tags):
        ms={j:s[j] for j in tags}
        return {j:-lag(j,t,ms) if j in ms else mu if j=='H' else lam if j=='R' else Q(0) for j in s}
    Z=sel('ICDE');Z1=sel('CDE')
    m6={j:Z[j]/h[j] for j in hon};m7={j:Z1[j]/h[j] for j in hon}
    f6={j:h[j]*sum(m6[k]*Q(J(p,i)-Gf(i)*J(p,a)/Gf(a)) for k,p in L.items()) for j,i in hon.items()}
    f7={j:h[j]*sum(m7[k]*Q(J(p,i)-Gf(i)*(J(p,a)*(i-c)/(Gf(a)*(a-c))+J(p,c)*(i-a)/(Gf(c)*(c-a)))) for k,p in L.items()) for j,i in hon.items() if j!='C'}
    cal={j:h[j]*Q(Gf(i)*(i-a)/(Gf(c)*(c-a)))/h['C'] for j,i in hon.items() if j!='C'}
    cols={j:[bb[j]*s[j],bb[j]*s[j]**2,Q(1)] for j in s}
    mat=[[cols[j][k] for j in 'HDE'] for k in range(3)]
    def det(A):
        (a,b,c),(d,e,f),(g,h,i)=A
        return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
    inv=[[((mat[(j+1)%3][(i+1)%3]*mat[(j+2)%3][(i+2)%3]-mat[(j+1)%3][(i+2)%3]*mat[(j+2)%3][(i+1)%3]))/det(mat) for j in range(3)] for i in range(3)]
    assert all(not (sum(mat[i][j]*inv[j][k] for j in range(3))-int(i==k)) for i in range(3) for k in range(3))
    A0={(i,j):Q(0) for i in s for j in s}
    A0['E','D']=-x*ga['D']
    def rhs(j):return [ga[j],bb[j]*s[j]**3/3+E(s[j]),tau*(s[j]-x)]
    f0,f1,f2=rhs('H')
    A0['D','H']=(f1-x*f0)/((y-x)*bb['D']*y)
    A0['E','H']=(f0-bb['D']*y*A0['D','H'])/(bb['E']*x)
    assert not A0['D','H']+A0['E','H']-f2
    ed=[(order[i],order[j]) for i in range(3) for j in range(i)]
    def read(vals):
        A=dict(A0)
        for ij,v in zip(ed,vals):A[ij]=v
        for j in order:
            rr=[v-sum(cols[i][k]*A[i,j] for i in order) for k,v in enumerate(rhs(j))]
            for i,r in zip('HDE',inv):A[i,j]=sum(n*w for n,w in zip(r,rr))
        def adv(j,Z):return sum(A[j,i]*Z[i] for i in s)
        def rr(j,k):return sum(ga[i]*s[i]**(k-1)*A[i,j] for i in s)-ga[j]*s[j]**k/(k+2)
        def ka(j):return lam*A['H',j]-mu*A['R',j]
        def mis(j,rf):
            return (rf(j) if j=='C' else mu*rf('H')+lam*rf('R'))-sum(lag(i,s[j],dict(I=z,D=y,E=x))*rf(i) for i in 'IDE')
        def cub(rf):return sum(sgn*mis(j,rf)/((s[j]-z)*(s[j]-x)*(s[j]-y)) for j,sgn in [('C',1),('H',-1)])
        res={str(6)+j:adv(j,Z)-f6[j] for j in 'CHDE'}
        res|={str(7)+j:adv(j,Z1)-cal[j]*adv('C',Z1)-f7[j] for j in 'HDE'}
        res|={str(2)+j:mis(j,lambda i:rr(i,2)) for j in 'CH'}
        res['3_']=cub(lambda i:rr(i,3));res['k_']=cub(ka)
        return res
    v0=read([Q(0)]*3);cols0=[]
    for k in range(3):
        e=[Q(0)]*3;e[k]=Q(1);v1=read(e);cols0.append({j:v1[j]-v0[j] for j in v0})
    return {j:[c[j] for c in cols0]+[v0[j]] for j in v0}
