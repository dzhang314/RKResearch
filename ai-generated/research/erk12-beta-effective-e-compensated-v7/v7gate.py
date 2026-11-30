"""Compensated virtual B7 rows and exact earlier chronological obstructions."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'erk12-beta-effective-e-degree-six'))
from literal6 import *
import sympy as sp
def beta():
    X=sp.Symbol('X');h=D
    q=wm(h,lambda p:sum(v/Q((i+1)*(i+2))for i,v in enumerate(co(p))))
    q0=P(X*(q.eval(Q(1,2))/Q(1,2)))
    b=(q0*P(sp.invert(q.as_expr(),h.as_expr(),X))).rem(h)
    assert b.eval(0)==0 and b.eval(Q(1,2))==1 and (q*b-q0).rem(h).is_zero
    for j in range(4):
        assert not sum(v/Q((i+1+j)*(i+2+j))for i,v in enumerate(co(b)))
    p=P(sp.integrate(h.as_expr(),(X,0,X)))
    assert (p-p.eval(Q(1,2))*b).rem(h).is_zero
    return b

def closure(q,B):
    H=q['H'];g=q['Z'];e=q['e']
    cs=[q[k]for k in ('x','y','d0','d1')]
    dd=[1/prod(c-x for j,x in enumerate(cs)if j!=i)for i,c in enumerate(cs)]
    si=[];rk=[]
    for f in (g,mul([0,1],add(g,xy(H,-1)))):
        pp=int0(f);r=add(pp,xy(B,-ev(pp,e)))
        val=[-ev(r,c)/ev(H,c)for c in cs]
        si.append(dot(dd,val))
        p0=[I(0)]*4
        for i,c in enumerate(cs):
            p0=add(p0,xy(nod([x for j,x in enumerate(cs)if j!=i]),dd[i]*val[i]))
        p9=add(r,mul(H,p0))
        co,rem=pdiv(p9,g)
        assert all(contains0(r)for r in rem)and len(co)==4 and co[-1].sign()
        rk.append(co)
    assert all(r.sign()for r in si)
    # Two exact cubics in the putative next clock d2. A full Sylvester
    # pivot enclosure proves that they share no root in any extension.
    ss=[]
    for pp in rk:
        for j in range(3):ss.append([I(0)]*j+pp+[I(0)]*(2-j))
    _,piv=solve_rect(ss,[I(0)]*6,6)
    assert len(piv)==6 and all(I.box(p).sign()for p in piv)
    print('Separated degree-eight already-causal divided cubics:',[r.show()for r in si],flush=True)
    print('Degree-nine next-clock Sylvester pivots:',[I.box(r).show()for r in piv],flush=True)

def test():
    q=certified()
    p=beta();B=[I(QF(str(v)))for v in co(p)]
    closure(q,B)
    A,c,b,P,nu,nv=build()
    S=shape(A[:14],catalog(7));M=list(S.values());T=list(S)
    rr=[q['e'],*[bracket(JP,QF(a,100),QF(b,100),230)for a,b in [(8,9),(26,27),(73,74),(91,92)]]]
    e=q['e'];V0=[dot(A[9],S[t][:9])-e**size(t)/size(t)for t in T]
    assert any(a.sign()for t,a in zip(T,V0,strict=True)if size(t)==7)
    for s in rr:
        target=[s**size(t)/size(t)+ev(B,s)*r for t,r in zip(T,V0,strict=True)]
        row,piv=solve_rect(M,target,14)
        assert all(contains0(dot(row,v)-r)for v,r in zip(M,target,strict=True))
        if s is e:assert all(contains0(a-b)for a,b in zip(row,A[9]+[I(0)]*5,strict=True))
    print('True first14 V7 rank and all five real virtual compensated rows, 5×85 original inputs verified.',flush=True)
if __name__=='__main__':test()
