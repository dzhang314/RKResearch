"""Literal e-first rank repair, with a genuinely released rough y ratio."""
from pathlib import Path
import sys
root=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(root/'erk12-off-one-earlier-rational-square'))
from square_certify import *
from ratio_free import design_free

def prepared(x,y,e,rho,di,d1i):
    f=design_free(x,y,e,I.box,rho)
    assert f['E'][1].sign() and all(contains0(t)for t in f['rem'])
    assert (rho-f['oldy']/f['oldx']).sign()
    d=ibro(f['g'],*di,215)
    assert ev(deriv(f['g']),d).sign()
    F,s=recover(f,d)
    assert s.sign()and (F[1]*F[1]-4*F[0]).sign()==-1
    P=gate([x,y,d],I.box,e,F,True)
    assert all(contains0(z)for z in gate([x,y,d],I.box,e,F)[1:])
    assert gate([x,y,d],I.box,e,F)[0].sign()
    d1=ibro(P['Q'],*d1i,195)
    assert ev(deriv(P['Q']),d1).sign() and all(contains0(t)for t in P['record'])
    rr=[u for j,u in enumerate(refs0)if (u-e).sign()]
    w=[I(0),e,x,y,d,d1]
    assert len(rr)==4 and all((a-b).sign()for j,a in enumerate(w+rr)for b in (w+rr)[:j])
    T=[[a**j for j in range(6)]+[P['H'](a)]for a in w]
    T.append([e**(j+1)/(j+1)for j in range(6)]+[I(0)])
    comps=[]
    for ix in (3,4,5):
        f,ps=solve_rect(T,[I(int(j==ix))for j in range(7)],7)
        assert all(I.box(v).sign()for v in ps)
        comps.append(P['G'](f[:6]))
    for j,RR in enumerate(comps):
        assert all(contains0(ev(RR,a))for a in w[:4+j])
    print('Exact released rho, d0,d1, and F:',rho.show(),d.show(),d1.show(),[v.show()for v in F],flush=True)
    return dict(**P,d1=d1,rr=rr,RR=comps,rho=rho)

def physical(P):
    e,x,y,d0,d1,H,F=[P[k]for k in ('e','x','y','b','d1','H','F')]
    z,o=I(0),I(1)
    A=[[I(QF(q))*e for q in row.split()]for row in rows]
    B6=[I(QF(w))*e for w in weights.split()]
    A.append(B6)
    def sol(D,b,r):
        ans,ps=solve_rect(list(D.values()),b,r)
        assert all(I.box(a).sign()for a in ps)
        assert all(contains0(dot(ans,u)-v)for u,v in zip(D.values(),b,strict=True))
        return ans
    f4=shape(A,T4)
    A.append(sol(f4,[x**size(t)/size(t)for t in T4],6))
    O5=shape(A,T5)
    eta=[(dot(A[8],O5[t][:8])-x**size(t)/size(t))/H(x)for t in T5]
    assert any(a.sign()for a in eta)
    powers=[sol(O5,[I(QF(1,j))if size(t)==j else z for t in T5],9)for j in range(1,6)]
    powers.append(sol(O5,eta,9))
    def base(r):return [sum(v*r**(j+1)for j,v in enumerate(p[:5]))+p[-1]*H(r)for p in zip(*powers,strict=True)]
    assert all(contains0(v-(B6[j]if j<7 else z))for j,v in enumerate(base(e)))
    assert all(contains0(v-(A[8][j]if j<8 else z))for j,v in enumerate(base(x)))
    for c in (y,d0,d1):A.append(base(c)+[z]*(len(A)-9))
    f5=shape(A,T5);f6=shape(A,T6)
    taps=[]
    for i in range(9,12):
        taps.append(sol(O5,[-v[i]for v in f5.values()],9)+[z]*(i-9)+[o])
    def row(c,i):
        u=base(c)+[z]*(i-9)
        for j,(r,t)in enumerate(zip(P['RR'],taps,strict=True),9):
            q=ev(r,c)/ev(F,c)
            if j>=i:assert contains0(q);continue
            u=[a+q*b for a,b in zip(u,t+[z]*(i-len(t)),strict=True)]
        return u
    A[10]=row(d0,10);A[11]=row(d1,11)
    v6=shape(A,T6)
    _,pv=solve_rect(list(v6.values()),[z]*len(v6),12)
    assert all(I.box(t).sign()for t in pv)
    for c in [e,*P['rr']]:
        u=row(c,12)
        assert all(contains0(dot(u,v)-c**size(t)/size(t))for t,v in v6.items())
    assert all(len(a)==i for i,a in enumerate(A))
    print('True e-before-x literal first-nine V5 rank9; first-twelve V6 rank12; all 185 actual virtual rows paid.',flush=True)
    return A

if __name__=='__main__':
    P=prepared(I(QF(2,5)),I(QF(17,100)),E,I(QF(-97,100)),(QF(236,1000),QF(237,1000)),
               (QF(489,1000),QF(491,1000)))
    physical(P)
