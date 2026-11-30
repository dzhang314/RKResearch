"""Bounded genuine pA / pCA-through-seven diagnostic on the exact echo chart."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"erk12-beta-single-b6-grade-eight-echo"))
from echo import *
from gate import T
FIX7=[x,y,z,*map(Q,['2122409/25000000','57/100','81/100','97/100'])]
@lru_cache(None)
def tpow(k):
    if not k:return Q(3)
    return -sum(Q(str(alg.MOD[3-i]))*tpow(k-i)for i in range(1,k))-k*Q(str(alg.MOD[3-k]))
def tr(z):
    u=F(z)
    return sum(Q(str(u.a[j]))*tpow(j)for j in range(3))
def find():
    J,W=gauss()
    # The three old-mesh causal z equations depend only on x,y,z.
    A,d,F0,h=linear_ingress(J)
    a,bk,t=FIX7[-3:]
    G=s.Poly(s.interpolate([(q,J.eval(q)/(1-q)**2)for q in (bk,t)]+[(a,1)],X),X,domain=s.QQ)
    assert all(G.eval(x)for x in FIX7) and G.gcd(J).degree()==0
    B7=nod(FIX7)
    R3=(-F0*G*P(1-X)*s.invert(B7*W,J)).rem(J)
    V=R3.monic();eps=1/R3.LC();N=B7*V
    assert (N*W+eps*F0*G*P(1-X)).rem(J).is_zero
    assert V.gcd(V.diff()*J*B7*F0*G*P(X*(X-E)*(1-X))).degree()==0
    alg.MOD=FP([FQ(str(v))for v in co(V)]);tpow.cache_clear()
    X0=F([0,1])
    def bf(a):return pe(F0*G,a)*eps/(a*(a-E)*pe(J*N.diff(),a))
    bz=bf(X0);bb=[bf(q)for q in FIX7]
    D=s.Matrix(3,3,lambda i,j:[Q(0),E,Q(1)][j]**i)
    b0,be,bt=D.inv()*s.Matrix([Q(1,i+1)-sum(w*q**i for w,q in zip(bb,FIX7,strict=True))-tr(bz*X0**i)for i in range(3)])
    assert all(bb) and bz/bz==1 and b0 and be and bt
    b=[b0]+[Q(0)]*6+[be]+bb
    pw,kh,kp=wdec(A,d,F0,h)
    AZ=row(X0,[list(map(lambda v:F(str(v)),r))for r in pw],
           list(map(lambda v:F(str(v)),kh)),list(map(lambda v:F(str(v)),kp)),F0,h)
    for q in FIX7[3:]:A.append(pad(list(map(C,row(q,pw,kh,kp,F0,h))),len(A)))
    A=[[Q(str(v))for v in r]for r in A]
    c=list(map(sum,A));assert c[8:]==FIX7 and len(A)==15
    p=[u*(1-v)for u,v in zip(b,c,strict=True)];pz=bz*(1-X0)
    D=P(X*(X-E))*N
    df=lambda q:pe(F0,q)/pe(D.diff(),q)
    nu=[df(Q(0))]+[Q(0)]*6+[df(E)]+[df(q)for q in FIX7];nz=df(X0)
    tau=-p[-1]*T(0,t)/(T(0,E)*nu[-1])
    R=[u*T(0,q)+tau*T(0,E)*w for u,q,w in zip(p,c,nu,strict=True)];Rz=pz*T(0,X0)+nz*(tau*T(0,E))
    assert not any(R[-2:]) and R[-3] and tau
    B1=lambda q:(1+2*q)*Q(1,3)
    U=[u+tau*w for u,w in zip(p,nu,strict=True)]
    Q1=[u*q+tau*E*w for u,q,w in zip(p,c,nu,strict=True)]
    g=[w*(q-E)for w,q in zip(nu,c,strict=True)]
    gz=nz*(X0-E)
    h0=[u*q for u,q in zip(g,c,strict=True)];hz=gz*X0
    f=lambda q:(q-E)*(q-t)*(q-bk)
    mu=R[-3]*(1-B1(a))/(nu[-3]*f(a))
    assert mu
    V0=[u*B1(q)+mu*w*f(q)for u,w,q in zip(R,nu,c,strict=True)]
    Vz=Rz*B1(X0)+nz*f(X0)*mu
    Ws=[g,U,Q1,h0];Zs=[gz,pz+nz*tau,pz*X0+nz*(tau*E),hz]
    O=[[Q(0)]*15,R,V0];Oz=[F(0),Rz,Vz]
    old=[list(r)for r in A];ex=[F(0) for _ in range(4)]
    # True actual profiles through size seven on all earlier donors.
    def profiles(T,maxn=100,la=None,laz=None,ae=None,aeL=None,aeZ=None):
        D={};U0={}
        for r in T:
            j=size(r)
            if j>maxn+1 and any(size(u)>6 for u in r):continue
            f0=[prod(U0[u][0][i]for u in r)for i in range(15)]
            fz=prod((U0[u][1]for u in r),start=F(1))
            l=prod(U0[u][2]for u in r)if la is not None else Q(0)
            k=prod(U0[u][3]for u in r)if ae is not None else Q(0)
            D[r]=f0,fz,l,k
            if j<=maxn:
                U0[r]=([j*(sum(a*f0[k]for k,a in enumerate(w))+(tr(ex[i-11]*fz)if i>=11 else 0))for i,w in enumerate(A)],
                       j*sum(a*b for a,b in zip(AZ,f0[:11],strict=True)),
                       0 if la is None else j*(eq(la,f0)+tr(laz*fz)),
                       0 if ae is None else j*(eq(ae,f0)+tr(aeZ*fz)+aeL*l))
        return D,U0
    D,_=profiles(catalog(7))
    for j in range(15):
        pos=list(range(max(j+1,12),15))
        rhs=[u[j]-sum(w[i]*A[i][j]for i in range(j+1,15))-(tr(wz*AZ[j])if j<11 else 0)
             for u,w,wz in zip(O,Ws[:3],Zs[:3],strict=True)]
        if pos:
            k=len(pos)
            v=sol([[w[i]for i in pos]for w in Ws[:k]],rhs[:k])
            assert all(eq([w[i]for i in pos],v)==u for w,u in zip(Ws[:3],rhs,strict=True)), (j, pos, [float(u-eq([w[i]for i in pos],v)) for w,u in zip(Ws[:3],rhs,strict=True)])
            for i,u in zip(pos,v,strict=True):A[i][j]+=u
        else:assert not any(rhs)
    m=[w[-3:]for w in Ws[:3]]
    ginv=[sol(m,[Q(i==j)for i in range(3)])for j in range(3)]
    ex[1:]=[sum(u*v for u,v in zip(Oz,r,strict=True))for r in zip(*ginv,strict=True)]
    def adj(w,wz):
        return ([sum(w[i]*A[i][j]for i in range(j+1,15))+(tr(wz*AZ[j])if j<11 else 0)for j in range(15)],
                sum(u*v for u,v in zip(ex,w[11:],strict=True)))
    assert all(adj(w,wz)==(u,uz)for w,wz,u,uz in zip(Ws[:3],Zs[:3],O,Oz,strict=True))
    a0,az=adj(h0,hz)
    M=[u[:11]+[tr(v*X0**j)for j in range(3)]for u,v,_,_ in D.values()]
    d0=rect(M,[-(eq(a0,u)+tr(az*v))for u,v,_,_ in D.values()],14,Q,True)
    vv=sol([w[11:]for w in Ws],[Q(0)]*3+[Q(1)])
    for i,u in enumerate(vv,11):
        for j in range(11):A[i][j]+=u*d0[j]
        ex[i-11]+=F(d0[11:])*u
    assert all(adj(w,wz)==(u,uz)for w,wz,u,uz in zip(Ws[:3],Zs[:3],O,Oz,strict=True))
    a0,az=adj(h0,hz);assert all(not(eq(a0,u)+tr(az*v))for u,v,_,_ in D.values())
    for r,(u,v,_,_)in D.items():
        if size(r)>6:continue
        for i in range(11,15):
            assert not(eq([x-y for x,y in zip(A[i],old[i],strict=True)],u[:i])+tr(ex[i-11]*v))
    aa,az=adj(nu,nz);assert aa[12]
    lam=1/aa[12]
    assert any(eq(aa,u)+tr(az*v)for t,(u,v,_,_)in D.items()if size(t)==7)
    L=[(old[7][i]if i<7 else Q(0))+lam*u for i,u in enumerate(aa)];Lz=az*lam
    assert L[12]==1 and sum(L)+tr(Lz)==E
    pL=tau/lam;bL=pL/(1-E)
    assert pL and p[7]-pL and bL and b[7]-bL
    origp=[u-(pL if i==7 else 0)for i,u in enumerate(p)];origb=[u-(bL if i==7 else 0)for i,u in enumerate(b)]
    fb,fbz=adj(origb,bz)
    ea=[(q-v-bL*u)/bt for q,v,u in zip(origp,fb,L,strict=True)]
    eaz=(pz-fbz-bL*Lz)/bt;el=pL/bt
    assert sum(ea)+tr(eaz)+el==1
    w0=-pL*T(0,E);w1=-pL*T(1,E)
    Ss=[w0*(-int(i==7)-lam*u)for i,u in enumerate(nu)];Ssz=-w0*lam*nz
    Ws1=[w1*(-int(i==7)-lam*u)+(Q(2,3)*tau*T(0,E))*g0+mu*u*f(c0)
         for i,(u,g0,c0)in enumerate(zip(nu,g,c,strict=True))]
    Wsz1=-w1*lam*nz+(Q(2,3)*tau*T(0,E))*gz+nz*f(X0)*mu
    a0,az=adj(origp,pz)
    assert [u+pL*v-q*T(0,x)for u,v,q,x in zip(a0,L,origp,c,strict=True)]==Ss
    assert az+pL*Lz-pz*T(0,X0)==Ssz and w0==-pL*T(0,E)
    a0,az=adj([u*x for u,x in zip(origp,c,strict=True)],pz*X0)
    assert [u+pL*E*v-q*T(1,x)for u,v,q,x in zip(a0,L,origp,c,strict=True)]==Ws1
    assert az+pL*E*Lz-pz*T(1,X0)==Wsz1 and w1==-pL*T(1,E)
    log('Actual full pA bound to live Δ; actual full pCA bound to the explicitly honest V7 residual.')
    data,_=profiles(catalog(11),10,L,Lz,ea,el,eaz)
    counts=[0]*4
    for r,(u,v,l,o)in data.items():
        j=size(r)
        if j<=10:
            assert l-u[7]-lam*(eq(nu,u)+tr(nz*v))==0;counts[2]+=1
        if j<=7:assert eq(Ws1,u)+tr(Wsz1*v)+w1*l==0;counts[3]+=1
        if j<=9:assert eq(origp,u)+tr(pz*v)+pL*l==Q(1,j*(j+1));counts[0]+=1
        if j<=10:assert eq(origb,u)+tr(bz*v)+bL*l+bt*o==Q(1,j);counts[1]+=1
    assert counts==[486,1205,1205,85]
    rt=tuple(sorted((((),)*7,())))
    u,v,l,_=data[rt]
    err=eq(origp,u)+tr(pz*v)+pL*l-Q(1,110)
    assert err==8*mu and err
    log('Exact rooted p9,b10,ΔV10,W1V7 counts',counts,'explicit p10 failure =8µ:',float(err))
    pts=[I(QF(str(i)))for i in [0,E,1,-F0.nth(0),*FIX7]]
    for P0,R in ((J,[('8/100','9/100'),('26/100','27/100'),('73/100','74/100'),('91/100','92/100')]),
                (V,[('26/100','27/100'),('73/100','74/100'),('91/100','92/100')])):
        vv=list(map(QF,map(str,co(P0))))
        for l,u in R:pts.append(bracket(vv,QF(l),QF(u),145))
    assert all((x-y).sign()for i,x in enumerate(pts)for y in pts[i+1:])
    log('Three oriented real variable clocks; safe actual stage recipe.')
if __name__=='__main__':find()
