"""Literal virtual B6 ingress, fixed reference quadrature, and outward replay."""
from early import *
from physical import solve_rect,contains0,families,n,out
from hole import shape,catalog,rows,weights,T4,T5,T6,size,Q,P,D,wm
from scalar import bracket,ibro
from math import prod

def live():
    d=certify();x,y,d0,d1,J4,H,R=[d[k]for k in ('x','y','d0','d1','j','h','R')]
    z=I(0);e=I(QF(1,2));one=I(1)
    q0=I(QF(1,42));qe=I(QF(64,525))
    cutoff=[I(QF(v))for v in ['37/100','67/100','41/50']]
    W=[I(QF(str(v)))for v in co(wm(D,lambda p:sum(v/Q((i+1)*(i+2))for i,v in enumerate(co(p)))))]
    B7=nod([x,y,d0,d1,*cutoff]);eps=I(QF(1,10**18))
    boxes=[(8,9),(26,27),(73,74),(91,92)]
    rr=[bracket(JP,QF(a,100),QF(b,100),250)for a,b in boxes]
    small=[z]*4
    for j,r in enumerate(rr):
        v=(r-e)*(1-r)/(ev(B7,r)*ev(W,r)*ev(deriv(J4),r))
        small=add(small,xy(nod([s for i,s in enumerate(rr)if i!=j]),v))
    P4=add(J4,xy(small,eps));N=mul(B7,P4)
    seeds=[ibro(P4,QF(a,100),QF(b,100),140)for a,b in boxes]
    eco=[z,x,y,d0,d1,*cutoff,*seeds,e,one]
    assert all((s-r).sign()for i,s in enumerate(eco+rr)for r in (eco+rr)[:i])
    assert all(ev(H,s).sign()and ev(deriv(N),s).sign()for s in eco[1:12])
    b0=q0-eps/(ev(deriv(H),z)*ev(N,z))
    bsplit=lambda t:-eps/(ev(H,t)*ev(deriv(N),t))
    A=[[I(QF(a)/2)for a in row.split()]for row in rows]
    B6=[I(QF(a)/2)for a in weights.split()]
    old=shape(A,T6)
    assert all(contains0(dot(B6,g)-e**size(t)/size(t))for t,g in old.items())
    A.append(solve_rect([old[t]for t in T4],[x**size(t)/size(t)for t in T4],6)[0])
    delta=[(dot(A[7],old[t])-x**size(t)/size(t))/ev(H,x)for t in T5]
    V5=shape(A,T5)
    A.append(solve_rect(list(V5.values()),[y**size(t)/size(t)+v*ev(H,y)for t,v in zip(T5,delta,strict=True)],8)[0])
    assert A[8][7].sign()and any(a.sign()for a in delta)
    vv=list(shape(A,T5).values())
    dec=[solve_rect(vv,[I(QF(1,k))if size(t)==k else z for t in T5],9)[0]for k in range(1,6)]
    dec.append(solve_rect(vv,delta,9)[0])
    analytic=lambda c:[sum(c**(j+1)*x for j,x in enumerate(w[:5]))+w[5]*ev(H,c)for w in zip(*dec,strict=True)]
    assert all(contains0(a-b)for a,b in zip(analytic(x),A[7]+[z,z],strict=True))
    assert all(contains0(a-b)for a,b in zip(analytic(y),A[8]+[z],strict=True))
    A.append(B6+[z,z])
    for c in (d0,d1):A.append(analytic(c)+[z]*(len(A)-9))
    V6=shape(A,T6)
    _,piv=solve_rect(list(V6.values()),[z]*len(V6),12)
    B5=list(shape(A,T5).values())
    taps=[]
    for i in (9,10,11):
        ts=solve_rect(vv,[-f[i]for f in B5],9)[0]+[z]*(i-9)+[one]
        assert all(contains0(dot(ts,f[:i+1]))for f in B5)
        assert any(dot(ts,f[:i+1]).sign()for f in V6.values())
        taps.append(ts)
    def rec(c,i):
        a=analytic(c)+[z]*(i-9)
        for j,(r,ta)in enumerate(zip(R,taps,strict=True),start=9):
            if j>=i:assert contains0(ev(r,c));continue
            a=[b+ev(r,c)*w for b,w in zip(a,ta+[z]*(i-len(ta)),strict=True)]
        return a
    A[10]=rec(d0,10);A[11]=rec(d1,11)
    for q in [*cutoff,*seeds]:A.append(rec(q,len(A)))
    assert len(A)==19
    V6=shape(A[:12],T6)
    _,piv2=solve_rect(list(V6.values()),[z]*len(V6),12)
    for d in rr:
        a=rec(d,12)
        assert all(contains0(dot(a,f)-d**size(t)/size(t))for t,f in V6.items())
    print('Actual 12-column V6 and 148 virtual B6 incoming conditions guarded; true y→x tap',A[8][7].show(),flush=True)
    c=[sum(a,z)for a in A[:7]]+[x,y,e,d0,d1,*cutoff,*seeds]
    ix=[0,7,8,*range(10,19)]
    b=[b0]+[z]*6+[bsplit(x),bsplit(y),qe/(1-e),bsplit(d0),bsplit(d1),*[bsplit(v)for v in [*cutoff,*seeds]]]
    p=[w*(1-r)for w,r in zip(b,c,strict=True)]
    assert all(v.sign()for i,v in enumerate(b)if i not in range(1,7))
    nu=[one/prod(c[i]-c[j]for j in ix if j!=i)if i in ix else z for i in range(19)]
    vv=[a*b for a,b in zip(nu,c,strict=True)]
    A.append([(u-v)/q0 for u,v in zip(p,out(A,b),strict=True)]);b.append(q0);p.append(z);c.append(one);nu.append(z);vv.append(z)
    assert all(contains0(sum(a,z)-r)for a,r in zip(A,c,strict=True))
    assert all(contains0(a-r)for a,r in zip(out(A,b),p,strict=True))
    def TT(j,r):
        return (1-r)*sum((i+1)*r**i for i in range(j+1))/((j+1)*(j+2))
    # T_j here indexes the exponent j, so T0=(1-X)/2.
    V6=shape(A,T6)
    for j in range(5):
        q0=out(A,[w*r**j for w,r in zip(p,c,strict=True)])
        q=[a-b*TT(j,r)for a,b,r in zip(q0,p,c,strict=True)]
        assert all(contains0(dot(q,v))for v in V6.values())
    print('Actual literal five paid V6 adjoint reads, independent of two V10 carriers. Four real ordinary perturbed sites:',
          [q.show()for q in seeds],flush=True)
    return A,c,b,p,nu,vv

def replay(data):
    A,c,b,p,nu,vv=data
    U={};count=[0]*6
    badn=None
    for t in families(12):
        k=n(t);flat=all(n(v)<=5 for v in t)
        if k>10 and not flat:continue
        v=[prod((U[r][i]for r in t),start=I(1))for i in range(20)]
        if k<=10:
            assert contains0(dot(nu,v))and contains0(dot(vv,v));count[0]+=1
            U[t]=[k*dot(a,v[:i])for i,a in enumerate(A)]
        pm=dot(p,v)-I(QF(1,k*(k+1)));bm=dot(b,v)-I(QF(1,k))
        if k<=7:assert contains0(pm);count[1]+=1
        if k<=8:assert contains0(bm);count[2]+=1
        if flat and k<=11:assert contains0(pm);count[3]+=1
        if flat:assert contains0(bm);count[4]+=1
        if k==9 and bm.sign()and badn is None:badn=t,bm
    assert count[:5]==[1205,85,200,572,913]
    if badn:print('Simple separated next ordinary profile:',badn[0],badn[1].show(),flush=True)
    print('Independent actual leaf-graft bound and carriers',count[:5],flush=True)
if __name__=='__main__':
    z=live()
    if '--all'in sys.argv:replay(z)
