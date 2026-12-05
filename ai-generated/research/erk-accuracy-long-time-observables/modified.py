#!/usr/bin/env python3
"""Signed principal and corrected-next modified vector fields; exact radial coefficients,
high-precision period-integral pendulum action/angle propagation."""
from prepare import BASE,Q,trees,fac,sym,canon
from functools import cache
import json,math
import mpmath as mp
M=json.loads((BASE/'methods.json').read_text())
D=json.loads((BASE/'design.json').read_text())
mp.mp.dps=75
def add(a,b,c=Q(1)):return tuple(x+c*y for x,y in zip(a,b))
def sc(a,c):return tuple(c*x for x in a)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def J(a):return(-a[1],a[0])
def mvec(q):return mp.mpf(int(Q(q).numerator))/int(Q(q).denominator)
def circ_field(code):
    # f(y)=L y+|y|² N y, orientation J.
    if code==0:return (Q(0),Q(1)),(Q(0),Q(1,2)),Q(3,2)
    return(Q(1),Q(2)),(Q(-1),Q(-1)),Q(1)
def mat(a,c):
    return add(sc(a,c[0]),J(a),c[1])
def circular_differentials(code,y=(Q(1),Q(0))):
    L,N,w=circ_field(code);I=dot(y,y);zero=(Q(0),Q(0))
    @cache
    def F(t):
        if not t:return add(mat(y,L),mat(y,N),I)
        if len(t)>3:return zero
        u=F(t[0])
        if len(t)==1:return add(add(mat(u,L),mat(u,N),I),mat(y,N),2*dot(y,u))
        v=F(t[1])
        if len(t)==2:return sc(add(add(sc(mat(y,N),dot(u,v)),mat(v,N),dot(y,u)),mat(u,N),dot(y,v)),2)
        q=F(t[2]);return sc(add(add(sc(mat(q,N),dot(u,v)),mat(v,N),dot(u,q)),mat(u,N),dot(v,q)),2)
    def derivative(a):
        return add(add(mat(a,L),mat(a,N),I),mat(y,N),2*dot(y,a))
    return F,derivative,w

def series_circ(tab,code,Ngrade):
    A,b=tab;L,N,w=circ_field(code)
    z=(Q(0),Q(0));y=(Q(1),Q(0));K=[]
    def conv(u,v):return [sum((dot(u[j],v[k-j])for j in range(k+1)),Q(0))for k in range(Ngrade)]
    for row in A:
        Y=[y]+[z]*(Ngrade-1)
        for i,a in enumerate(row):
            if a:
                for k in range(1,Ngrade):Y[k]=add(Y[k],K[i][k-1],a)
        I=conv(Y,Y);F=[]
        for k in range(Ngrade):
            v=mat(Y[k],L)
            for j in range(k+1):v=add(v,mat(Y[k-j],N),I[j])
            F.append(v)
        K.append(F)
    out=[y]+[z]*Ngrade
    for k in range(1,Ngrade+1):
        q=z
        for i,a in enumerate(b):
            if a:q=add(q,K[i][k-1],a)
        out[k]=q
    dif=[];yf=y
    for k in range(Ngrade+1):
        dif.append(add(out[k],yf,-w**k/Q(math.factorial(k))))
        yf=J(yf)
    return dif
def contract(e,ts,F):
    z=(Q(0),Q(0))
    for a,t in zip(e,ts):
        if a:z=add(z,F(t),a)
    return z
def exact_periodic():
    out={}
    for code in (0,2):
        F,Df,w=circular_differentials(code);out[str(code)]={}
        for name,r in M.items():
            p=r['order'];e,n=map(lambda z:list(map(Q,z)),r['conventional']);m=list(map(Q,r['modifiedNext']))
            d=contract(e,trees(p+1),F);raw=contract(n,trees(p+2),F);md=contract(m,trees(p+2),F)
            tab=tuple(tuple(map(Q,a))for a in r['A']),tuple(map(Q,r['b']))
            # Independent direct polynomial RK step expansion.
            ss=series_circ(tab,code,p+2)
            assert not any(any(z)for z in ss[1:p+1])and ss[p+1]==d and ss[p+2]==raw,(name,code)
            # Rotational equivariance implies Dd f = omega J d on this orbit.
            assert md==add(raw,add(Df(d),J(d),w),Q(-1,2)),(name,code)
            # For a radial Hamiltonian, odd local grades have purely tangential
            # error by reversibility. These are exact zeros, not small coefficients.
            if code==0:
                assert not d[0 if p%2==0 else 1]
            def obs(a):
                return (2*a[0],a[1] if code==0 else a[1]-a[0])
            out[str(code)][name]=dict(d=list(map(str,d)),m=list(map(str,md)),rawNext=list(map(str,raw)),
               leadingObservable=list(map(str,obs(d))),nextObservable=list(map(str,obs(md))))
    return out

def pendulum_columns(y):
    q,v=y;ss,cc=mp.sin(q),mp.cos(q);z=(mp.mpf(0),mp.mpf(0));ds=(-ss,-cc,ss,cc)
    @cache
    def F(t):
        if not t:return(v,-ss)
        if len(t)==1:
            a=F(t[0]);return(a[1],-cc*a[0])
        ans=ds[len(t)%4]
        for u in t:
            a=F(u)[0]
            if not a:return z
            ans*=a
        return (z[0],ans)
    return F
def phase_gradient(q,v,m,phi,K,Kp):
    s=mp.sin(q/2);c=v/2
    ep=(mp.sin(q),v)
    ph=(c*mp.cos(q/2)/(2*m),-s/(2*m))
    FF=mp.ellipf(phi,m);Fm=mp.diff(lambda a:mp.ellipf(phi,a),m)
    A=mp.pi/(2*K)/mp.sqrt(1-m*mp.sin(phi)**2)
    B=mp.pi/(2*K)*(Fm-Kp/K*FF)
    return tuple(A*x+B*y/2 for x,y in zip(ph,ep))

def pendulum_integrals(N):
    m=mp.mpf(1)/4;K=mp.ellipk(m);Kp=mp.ellipe(m)/(2*m*(1-m))-K/(2*m);P=4*K
    freqp=-mp.pi*Kp/(4*K*K)
    ts={n:trees(n)for n in range(5,11)}
    V={n:[[mp.mpf(0) for t in ts[n]]for j in range(3)]for n in ts}
    rawmax=mp.mpf(0)
    for j in range(N):
        tt=P*j/N;u=2*mp.pi*j/N
        s=mp.ellipfun('sn',tt,m);c=mp.ellipfun('cn',tt,m)
        q=2*mp.asin(s/2);v=c;phi=mp.atan2(s,c)
        a=(mp.sin(q),v);b=phase_gradient(q,v,m,phi,K,Kp);F=pendulum_columns((q,v))
        # Periodic antiderivative weight for an odd-under-reflection function.
        C=P**2/(mp.pi*N)*sum(mp.sin(k*u)/k for k in range(1,N//2))
        for n,ls in ts.items():
            zz=V[n]
            for k,t in enumerate(ls):
                f=F(t);aa=dot(a,f);bb=dot(b,f)
                zz[0][k]+=P/N*aa;zz[1][k]+=P/N*bb
                if n%2:zz[2][k]+=C*aa
    for n,z in V.items():
        # Reflection (q,v)->(-q,v) and time reversal imply exact parity.
        if n%2:
            rawmax=max(rawmax,max(map(abs,z[0])));z[0]=[mp.mpf(0)]*len(z[0])
        else:
            rawmax=max(rawmax,max(map(abs,z[1])));z[1]=[mp.mpf(0)]*len(z[1])
            z[2]=[P*a/2 for a in z[0]]
    assert rawmax<mp.mpf('1e-58'),str(rawmax)
    out={}
    for name,r in M.items():
        p=r['order'];e=list(map(mvec,r['conventional'][0]));m1=list(map(mvec,r['modifiedNext']))
        out[name]=[
          tuple(dot(e,a)for a in V[p+1]),tuple(dot(m1,a)for a in V[p+2])]
    return out,P,freqp,rawmax
def main():
    C=exact_periodic();a,P,wp,r=pendulum_integrals(64);b,_,_,s=pendulum_integrals(128)
    err=max(abs(u-v)/(1+abs(v))for n in a for x,y in zip(a[n],b[n])for u,v in zip(x,y))
    print('pendulum periodic quadrature 64/128 max scaled error',mp.nstr(err,10),'parity residual',mp.nstr(max(r,s),8),flush=True)
    if err>mp.mpf('1e-18'):
        a=b;b,_,_,s=pendulum_integrals(256);err=max(abs(u-v)/(1+abs(v))for n in a for x,y in zip(a[n],b[n])for u,v in zip(x,y))
        print('128/256 max scaled error',mp.nstr(err,10),flush=True)
    assert err<mp.mpf('1e-12')
    ans=dict(radial=C,pendulum={n:[[mp.nstr(v,60)for v in z]for z in xx]for n,xx in b.items()},
        period=mp.nstr(P,70),frequencyDerivative=mp.nstr(wp,65),quadratureReplay=mp.nstr(err,20))
    (BASE/'modified.json').write_text(json.dumps(ans,sort_keys=True,indent=1)+'\n')
if __name__=='__main__':main()
