"""Actual ξ=u scalar and fourth-gate assembly for continuous p,u."""
from u_zero import std
from polys import ar,sum_poly
from math import prod

def dot(A,B):
    return sum(a*b for a,b in zip(A,B))
def cross(A,B):
    return [A[1]*B[2]-A[2]*B[1], A[2]*B[0]-A[0]*B[2], A[0]*B[1]-A[1]*B[0]]
def gauss(M,b):
    """Deterministic Doolittle pivots; outward AD checks literal division guards."""
    A=[list(row)+[s]for row,s in zip(M,b)]
    piv=[]
    for i in range(len(A)):
        v=A[i][i];piv.append(v)
        A[i]=[x/v for x in A[i]]
        for j in range(len(A)):
            if j!=i:
                v=A[j][i]
                A[j]=[x-v*y for x,y in zip(A[j],A[i])]
    return [row[-1]for row in A],piv

def config(F,p,u):
    mul,lp,nd,ev,ip,J,dv=ar(F)
    z,o=F(0),F(1)
    s=u*(4-3*u)/(6-4*u)
    t=(18*p*u**4-72*p*u**3+100*p*u*u-48*p*u+13*u**3-48*u*u+58*u-24)/(4*p*u*(u-2)*(u-1))
    d=std(p,s,u,F)
    q,jq,E,S=d['q'],d['jq'],d['E'],d['RS']
    X0=[ev(f,t)for f in jq]
    S0=[ev(f,t)for f in S]
    i,j=1,2
    pivot=X0[i]*E[j]-X0[j]*E[i]
    vt=(S0[i]*E[j]-S0[j]*E[i])/pivot
    eta=(S0[i]*X0[j]-S0[j]*X0[i])/pivot
    raw_high=[vt*x-eta*e-s for x,e,s in zip(X0,E,S0)]
    L,lin=d['L'],d['lin'];dp,ds=d['df'][:2]
    dx=[ev(q[0],t),ev(q[1],t)+4*L(t)/vt,ev(q[2],t)-(1-p*t)/vt]
    jj=[[v/p**j for j,v in enumerate(h)] for h in jq]
    Ri=[lp(jj[i],jj[0],-dx[i]/dx[0])for i in (1,2)]
    ps=[p*p0 for p0 in [o,s,u,t]]
    EF=nd(ps)
    ES=[nd(x for j,x in enumerate(ps)if i!=j)for i in (0,1,3)]
    KA=nd([z,o])
    def row(r):
        B=[[],[],[],[],[]]
        for h in range(5):
            g0,g1,gt=[J(mul(mul(g,KA),[-r,o]),h)for g in ES]
            A0,A1=g0*dp/(1-p),g1*ds/(1-p*s)
            B[0].append(J(mul(Ri[0],KA),h))
            B[1].append(J(mul(Ri[1],KA),h))
            B[2].append(J(mul(mul(EF,KA),[-r,o]),h))
            B[3].append(lin(A0,A1,u))
            B[4].append(gt-vt*lin(A0,A1,t))
        return B
    return dict(p=p,s=s,u=u,t=t,tau=o/p,vt=vt,eta=eta,L=L,lin=lin,dp=dp,ds=ds,dx=dx,jj=jj,q=q,jq=jq,
        row=row,EF=EF,KA=KA,ps=ps,E=E,pivot=pivot,raw_high=raw_high)

def build(p,u,r,F,pivot=(0,1,2,3)):
    c=config(F,p,u)
    B=c['row'](r)
    Q1=[B[i]for i in pivot]
    W,pivs=gauss([h[:4]for h in Q1],[-h[4]for h in Q1])
    W+=[F(1)]
    resid=[dot(row,W)for row in B]
    mi=next(i for i in range(5)if i not in pivot)
    mul,lp,nd,ev,ip,J,dv=ar(F)
    K,W0=c['KA'],mul(c['KA'],W)
    ys=[*c['ps'],r]
    g=[J(mul(nd(x for j,x in enumerate(ys)if i!=j),W0)) for i in range(5)]
    p,s,u,t,tau,vt,eta=[c[x] for x in ('p','s','u','t','tau','vt','eta')]
    d0=g[0]*c['dp']/(1-p);d1=g[1]*c['ds']/(1-p*s)
    B=lambda y:c['lin'](d0,d1,y)
    Bprime=(d0-d1)/(1-s)
    R=r/p;qr=[ev(q,R)for q in c['q']]
    dxr=[g[4]*v for v in qr];dxr[1]+=4*c['L'](R)*B(R);dxr[2]-=(1-r)*B(R)
    xstar=cross(c['dx'],dxr)
    f=sum_poly([[k*v for v in q]for k,q in zip(xstar,c['jj'])],lp)
    A=[J(mul(q,W0))for q in c['jj']]
    ct=ev(c['EF'],r)*A[0]/(g[4]*c['dx'][0])
    S2=nd([F(1),s]);T=lambda y:ev(S2,y)
    lU=T(tau)*(tau-t)/(T(u)*(u-t))
    Axi=-g[2]
    A1=-Bprime*(tau-u)*T(tau)*eta/T(t)-g[2]*lU
    return dict(c=c,r=r,W=W,pivs=pivs,g=g,ct=ct,A1=A1,Axi=Axi,Bprime=Bprime,
        f=f,xstar=xstar,qs=A,dxr=dxr,rs=resid,mi=mi,B=B,
        contact=lambda v:J(mul(mul(f,K),dv(W,v))))
def equations(p,r,v,F,u=None,pivot=(0,1,2,3),full=False):
    if u is None:u=F(6,5)
    m=build(p,u,r,F,pivot)
    FF=[m["rs"][m["mi"]],ar(F)[3](m['W'],v),m['contact'](v)]
    if full:return FF,m
    return FF
