"""Actual d4=1 full pCA scalar gate with four untouched tail columns."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'erk12-beta-off-reference-full-pa'))
from scalar_pa import *

def calc_data(mode):
    if mode is I.box:d=certify()
    else:d=construction([mp.mpf(v)for v in CENT],mode,True)
    e=mode(QF(1,2));one=mode(QF(1));zero=mode(QF(0))
    x,y,a,b,j=[d[k]for k in ('x','y','d0','d1','j')]
    refs=[mode(bracket(JP,QF(l,100),QF(u,100),250))for l,u in [(8,9),(26,27),(73,74),(91,92)]]
    W=list(map(mode,[QF(str(v))for v in co(wm(D,lambda p:sum(z/Q((k+1)*(k+2))for k,z in enumerate(co(p)))))]))
    R=[]
    for i in range(3):
        s=[zero]*4
        for k,r in enumerate(refs):
            m=2*(r-e)*r**i/((1-r)*(r-x)*(r-y)*ev(W,r)*ev(deriv(j),r))
            s=add(s,xy(nod([v for k1,v in enumerate(refs)if k1!=k]),m))
        R.append(s)
    mat=[[-ev(j,q),ev(R[0],q),ev(R[1],q)]for q in (a,b,one)]
    bw=[-q*ev(j,q)for q in (a,b,one)]
    bw1=[-ev(R[2],q)for q in (a,b,one)]
    pp=solve_rect(mat,bw,3)[0];qq=solve_rect(mat,bw1,3)[0]
    # C5 numerical/interval dependence remains exact affine in m2.
    return d,refs,W,R,pp,qq,mode

def gate(theta,d,relative=0):
    ctx,refs,W,R,p1,q1,C=d
    e=C(QF(1,2));o=C(QF(1));x,y,b,a,J4=[ctx[k]for k in ('x','y','d0','d1','j')]
    m2=theta*C(QF(1,10**6))
    bet,m0,m1=[p+q*m2 for p,q in zip(p1,q1,strict=True)]
    M=[m0,m1,m2]
    C5=mul([-bet,1],J4)
    for r,s in zip(R,M,strict=True):C5=add(C5,xy(r,s))
    q,rem0=pdiv(C5,nod([b,a,o]))
    disc=q[1]**2-4*q[0]
    sq=disc.sqrt()if isinstance(disc,(I,AD))else mp.sqrt(disc)
    roots=[(-q[1]+sgn*sq)/2 for sgn in (-1,1)]
    d2,d3=roots[1-relative],roots[relative]
    A=ev(M,o)/ev(J4,o);Ap=(ev(deriv(M),o)-A*ev(deriv(J4),o))/ev(J4,o)
    H=ev(M,d3)/ev(J4,d3)
    eq=Ap*(1-(1+2*d3)/3)*H-A*(A-H)
    return eq,dict(d2=d2,d3=d3,M=M,C5=C5,Ap=Ap,A=A,H=H,rem=rem0,w=d)

def real_root():
    base=calc_data(I.box)
    a,b=QF('0.72818'),QF('0.72819')
    fn=lambda x:gate(I(x),base,0)[0]
    s0=fn(a).sign();assert s0*fn(b).sign()==-1
    for _ in range(130):
        m=(a+b)/2;q=fn(m).sign()
        if not q:break
        if q==s0:a=m
        else:b=m
    root=I(a,b)
    def lift(z):
        if isinstance(z,dict):return {k:lift(v)for k,v in z.items()}
        if isinstance(z,list):return [lift(v)for v in z]
        return AD(z)
    d2=(*[lift(c)for c in base[:-1]],AD)
    dv=gate(AD(root,[1,0,0]),d2,0)[0].g[0]
    assert dv.sign()
    g,d=gate(root,base,0)
    ctx,rr,*_=base
    p=[I(0),I(1),I(QF(1,2)),ctx['x'],ctx['y'],ctx['d0'],ctx['d1'],d['d2'],d['d3'],*rr]
    assert all((a-b).sign()for i,a in enumerate(p)for b in p[:i])
    assert all(d[k].sign()for k in ('A','Ap','H'))
    print('Exact d4=1 real scalar root',root.show(),'strict derivative',dv.show(),'d2/d3',
          d['d2'].show(),d['d3'].show(),flush=True)
    return d

if __name__=='__main__':real_root()
