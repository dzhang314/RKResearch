"""Independent exact initial y defect and outward old-source sensitivities."""
from pathlib import Path
import sys
p=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(p/'erk12-beta-released-five-fourth-hole'))
from scalar import *
sys.path.insert(0,str(p/'erk12-beta-released-five-parallel-three-adjoints'))
def old():
    raw=exact();A=raw[0][:9];c=[sum(row,F(0))for row in A];y=c[8]
    T=((),)*5
    Z=shape(A,T6)
    assert all(eq(A[8],Z[t][:8])==y**size(t)/size(t)for t in T5)
    eta=eq(A[8],Z[T][:8])-y**6/6
    assert eta
    WR=tpoly(wm(D,lambda p:sum(v/Q((j+1)*(j+2))for j,v in enumerate(co(p)))))
    cq=pol(WR,y)/(y*(y-F(str(E))))
    assert cq
    cn=cq*eta
    assert cn
    x,y,bi,m=orient()
    cv=lambda u:pol([QF(str(u.a[i]))for i in range(12)],bi)
    print('Exact genuine old y size-six bush defect:',cv(eta).show(),flush=True)
    print('Exact q_y·J3(y):',cv(cq).show(),flush=True)
    z=cv(6*cn);assert -QF(6,10**7)<z.lo<=z.hi<-QF(59,10**8)
    print('Inherited first-Beta root error, with three new leaves:',z.show(),flush=True)
def sensitivity():
    from physical import physical,contract,solve_rect,mid,dot0,contains0,out,CENT,core,environment,fq_m
    data=contract(); A,c,b,p,S=physical(data,I.box,quiet=True)
    V=shape(A,T6);M5=[z[:9]for t,z in V.items()if size(t)<=5]
    E0=[]
    for j in (9,10,11):
        L,_=solve_rect(M5,[-z[j]for t,z in V.items()if size(t)<=5],9)
        t=L+[I(0)]*(j-9)+[I(1)]+[I(0)]*(19-j)
        assert len(t)==20;E0.append(t)
    t4=lambda v:(1-v)*(1+2*v+3*v*v+4*v*v*v)/20
    Q3=[x-y*t4(v)for x,y,v in zip(out(A,[y*v**3 for y,v in zip(p,c,strict=True)]),p,c,strict=True)]
    G=[[dot0(k,f)for k in E0]for f in V.values()]
    R=[dot0(Q3,f)for f in V.values()]
    a,piv=solve_rect(G,R,3)
    assert all(contains0(dot0(a,d)-v)for d,v in zip(G,R,strict=True))
    assert all(q.sign()for q in a)and all(q.sign()for q in piv)
    print('Three independent actual V6 response pivot bounds:',[q.show()for q in piv],flush=True)
    print('W3 residual coordinates in the literal d0/e/d1 tap basis:',[q.show()for q in a],flush=True)
    # Compare all actual size-at-most-six rows against the inherited field
    # formula, including the old B6 e correction and true repeated row.
    y=data['y'];J=data['J'];W=data['W'];e=data['e']
    amp=pol(W,y)/(y*(y-e))
    assert all(contains0(v-amp*(dot0(A[8],f[:8])-y**size(t)/size(t)))for (t,f),v in zip(V.items(),R,strict=True))
if __name__=='__main__':old();sensitivity()
