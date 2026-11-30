"""Exact low ingress and eight-site real mesh for the paid physical square."""
from ratio import *
from pathlib import Path
import sys
r=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(r/'erk12-beta-released-five-parallel-three-adjoints'))
# early has already loaded the adjacent certify; the primitive lives in physical.
from physical import solve_rect,contains0,out,mid,choose,families,n
from hole import shape,size,catalog,rows,weights,T4,T5,T6

E=refs0[2]
DZ=QF(1,2561328)

def verify():
    x,y=I(QF(2,5)),I(QF(17,100))
    f=design(x,y,E,I.box)
    assert all(contains0(r)for r in f['rem'])
    assert all(f[k].sign()for k in ('oldx','oldy','rho'))
    assert f['E'][1].sign() and f['g'][-1].sign()
    d=ibro(f['g'],QF(237,1000),QF(238,1000),223)
    assert ev(deriv(f['g']),d).sign()
    F,t=recover(f,d)
    assert t.sign() and (F[1]*F[1]-4*F[0]).sign()==-1
    P=gate([x,y,d],I.box,E,F,True)
    assert all(contains0(z)for z in gate([x,y,d],I.box,E,F))
    d1=ibro(P['Q'],QF(490,1000),QF(492,1000),198)
    assert ev(deriv(P['Q']),d1).sign() and all(contains0(t)for t in P['record'])
    y=[I(0),P['e'],P['x'],P['y'],P['b'],d1]
    m=[I.box(a)for a in y]
    rr=[a for i,a in enumerate(refs0)if i!=2]
    assert all((a-b).sign()for k,a in enumerate([*m,*rr])for b in [*m,*rr][:k])
    assert all(P['H'](a).sign()for a in m[2:3]+m[3:])
    assert P['defect0'].sign()and P['E'][1].sign()
    cx=[P['x'],P['y'],P['e'],P['b'],d1]
    M=[[t**j for j in range(6)]+[P['H'](t)]for t in m]
    M.append([P['e']**(j+1)/(j+1)for j in range(6)]+[I(0)])
    RR=[]
    for t in (P['e'],P['b'],d1):
        ix=next(i for i,a in enumerate(m)if a is t)
        b0=[I(int(k==ix))for k in range(7)]
        sol,piv=solve_rect(M,b0,7)
        assert all(I.box(a).sign()for a in piv)
        RR.append(P['G'](sol[:6]))
    for i,R0 in enumerate(RR):
        c=[I(0),P['x'],P['y'],P['e'], *([P['b']]if i>=1 else []), *([d1]if i>=2 else [])]
        assert all(contains0(ev(R0,t))for t in c)
    print('Exact one-cubic d0 and separate real d1, with literal complex-conjugate poles:',[a.show()for a in F],flush=True)
    print('Shifted actual old e and three real donors x,y,d0,d1:',[t.show()for t in cx],flush=True)
    return dict(**P,d1=d1,rr=rr,RR=RR)

def mesh(P):
    x,y,e,d0,d1,h,F=[P[k]for k in ('x','y','e','b','d1','h','F')]
    one,z=I(1),I(0)
    delta=I(DZ)
    W=[sum(h[i+j+1]/(j+1)for j in range(len(h)-1-i))for i in range(len(h)-1)]
    bw=lambda a:ev(W,a)/ev(deriv(h),a)
    Z=nod([z,e,x,y,d0,d1])
    rr=P['rr'];mean=sum(rr)/4;alpha=-delta/sum((a-mean)**2 for a in rr)
    R3=[z]*4
    for j,a in enumerate(rr):
        n0=nod([q for i,q in enumerate(rr)if i!=j])
        R3=add(R3,xy(n0,alpha*(a-mean)*ev(F,a)**2/(bw(a)*ev(Z,a)*ev(n0,a))))
    assert all(bw(u).sign()==1 for u in [z,e,*rr])
    J=nod(rr);K=mul(J,nod([I(-4),I(-2),I(2)]))
    fmod=lambda R:(pdiv(R,F)[1]+[z,z])[:2]
    a,b=fmod(mul(h,h))
    dd=a*(a-b*F[1])+b*b*F[0]
    assert dd.sign()
    inv=[(a-b*F[1])/dd,-b/dd]
    L=fmod(mul(mul(Z,K),inv))
    T=fmod(add(mul(mul(Z,R3),inv),[z]+L))
    assert L[1].sign()
    t=T[1]/L[1]
    al=T[0]-t*L[0]
    assert al.sign()
    Q=add(mul(K,[-t,one]),R3);N=mul(Z,Q)
    roo=[ibro(Q,QF(a,10**6),QF(b,10**6),165)for a,b in
         [(98400,98404),(272090,272096),(304518,304521),(802004,802007),(960175,960179),
          (-4000004,-4000001),(-1999992,-1999988),(1999993,1999998)]]
    assert all(ev(deriv(Q),r).sign()for r in roo)
    G=fmod(add(N,xy(mul(h,h),-al)))
    assert all(contains0(a)for a in G)
    c=[z,x,y,e,d0,d1,*roo]
    cu=c+[one,*rr]
    assert all((u-v).sign()for i,u in enumerate(cu)for v in cu[:i])
    ifc=lambda u:ev(F,u)
    assert all(ifc(u).sign()==1 for u in c)
    fR=[z,e,*rr];wR=[bw(u)for u in fR]
    weights=[]
    for u in c:
        L,_=pdiv(N,[-u,one])
        Q0=ev(deriv(N),u)
        weights.append(ifc(u)*(sum(w*ev(L,a)/ifc(a)for a,w in zip(fR,wR,strict=True))+delta)/Q0)
    assert all(t.sign()for t in weights)
    for j in range(12):
        assert contains0(sum(v*u**j for v,u in zip(weights,c,strict=True))-I(QF(1,j+1)))
    H=lambda u:ev(h,u)/ifc(u)
    assert all(contains0(sum(w*H(u)*u**j for u,w in zip(c,weights,strict=True)))for j in range(7))
    assert all(contains0(sum(w*H(u)**2*u**j for u,w in zip(c,weights,strict=True)))for j in range(2))
    assert contains0(sum(ifc(u)*H(u)**2/ev(deriv(N),u)for u in c))
    print('Exact real square-pay mesh, N/h² modulo F constant:',al.show(),flush=True)
    print('Eight separated simple effective clock brackets:',[u.show()for u in roo],
          '; all b mass guards, final',weights[-1].show(),flush=True)
    return roo,weights,N

if __name__=='__main__':
    P=verify()
    mesh(P)
