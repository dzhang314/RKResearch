#!/usr/bin/env python3
"""Analytic guard and reset sensitivity checks, separate from numerical RK accuracy."""
from models import *
from pathlib import Path
import json,math,statistics
def matvec(A,x):return tuple(sum(a*b for a,b in zip(row,x))for row in A)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def DR(s,m):
    # These reset extensions match the projection to the guard in run.py.
    if s.id=='bouncing-ball':return ((Q(0),Q(0)),(Q(0),Q(-3,4)))
    if s.id=='spring-block-stick-slip':
        return ((Q(0),Q(0)),(Q(0),Q(0)))if m==0 else ((Q(1),Q(0)),(Q(0),Q(0)))
    return ((Q(0),),)
def direction(s,m):
    if s.id=='bouncing-ball':return (Q(1),Q(1,3))
    if s.id=='spring-block-stick-slip':return (Q(1),Q(0))if m==0 else(Q(1,3),Q(1))
    return (Q(1),)
def nearroot(s,m,t,y,eps):
    l=-4*eps;r=4*eps
    def go(u):
        z=flow(s,m,t,y,u);return guard(s,m,t+u,z),z
    assert go(l)[0]>0 and go(r)[0]<0,(s.id,m)
    while r-l>F(2)**-260:
        c=(l+r)/2
        if go(c)[0]>0:l=c
        else:r=c
    a=(l+r)/2;return a,go(a)[1]

def run():
    out={}
    with G.context(precision=320):
        for s in models():
            E,final,md=event_centres(s);kinds=set();out[s.id]={}
            for e in E:
                k=e['kind']
                if k in kinds:continue
                kinds.add(k);m=e['mode'];pm=e['afterMode'];t=e['time'];ym=e['minus'];yp=e['plus']
                a=rhs(s,m,t,ym);b=rhs(s,pm,t,yp);g=tuple(F(x)for x in grad(s,m))
                D=tuple(tuple(F(v)for v in row)for row in DR(s,m));da=matvec(D,a);den=dot(g,a)
                assert den<0
                S=tuple(tuple(D[i][j]+(b[i]-da[i])*g[j]/den for j in range(len(g)))for i in range(len(g)))
                v=tuple(F(x)for x in direction(s,m));predt=-dot(g,v)/den;pred=matvec(S,v)
                rr=[]
                for j in (12,16,20,24,28):
                    eps=F(2)**-j;y=tuple(a+eps*b for a,b in zip(ym,v))
                    dt,z=nearroot(s,m,t,y,eps);zp,new=reset(s,m,t+dt,z);assert new==pm
                    common=flow(s,pm,t+dt,zp,-dt)
                    a0=tuple((a-b)/eps for a,b in zip(common,yp));t0=dt/eps
                    d=max(abs(a-b)for a,b in zip(a0,pred));dd=abs(t0-predt)
                    rr.append(dict(perturbationBits=j,eventTimeDerivativeError=float(dd),
                       saltationDerivativeError=float(d),observedTimeDerivative=float(t0),
                       observedCommonTimeDerivative=list(map(float,a0))))
                assert rr[-1]['saltationDerivativeError']<1e-6 and rr[-1]['eventTimeDerivativeError']<1e-6,(s.id,k,rr)
                out[s.id][k]=dict(guardSlope=float(den),resetJacobian=[list(map(float,r))for r in D],
                    saltation=[list(map(float,r))for r in S],perturbationDirection=list(map(float,v)),
                    predictedTimeDerivative=float(predt),predictedStateDerivative=list(map(float,pred)),runs=rr)
    return out

def missed_crossing():
    # Pure calibration, not an additional application. The integrated scalar
    # x(t)=(t-1/2)^2-epsilon^2 stays positive at the two macro endpoints.
    # A latching flag switches permanently from 0 to 1 on the first downward root.
    rr=[]
    for eps in (Q(1,8),Q(1,64),Q(1,512),Q(1,4096)):
        c=Q(1,4)-eps*eps
        assert c>0 and -eps*eps<0
        delta=eps*eps/100
        with G.context(precision=256):
            dt=F(eps)-G.sqrt(F(eps*eps-delta));pred=F(delta)/(2*F(eps))
            rr.append(dict(epsilon=str(eps),g0=str(c),g1=str(c),middle=str(-eps*eps),
                trueFirstEvent=str(Q(1,2)-eps),firstSlope=str(-2*eps),trueLatch=1,
                endSignLatch=0,perturbation=str(delta),timingChange=float(dt),
                linearizedTimingChange=float(pred),ratio=float(dt/pred)))
    return dict(twoCrossingCases=rr,tangentCase=dict(g0='1/4',g1='1/4',minimum=0,
                trueTouchTime='1/2',note='A tangency is not a transverse crossing; equality-triggered logic cannot rely on sign change.'))
if __name__=='__main__':
    ans=dict(saltation=run(),missedCrossing=missed_crossing())
    (BASE/'saltation.json').write_text(json.dumps(ans,sort_keys=True,indent=1)+'\n')
    for s,z in ans['saltation'].items():
        for k,v in z.items():print(s,k,'slope',v['guardSlope'],'saltation',v['saltation'],'final derivative errors',v['runs'][-1]['eventTimeDerivativeError'],v['runs'][-1]['saltationDerivativeError'])
