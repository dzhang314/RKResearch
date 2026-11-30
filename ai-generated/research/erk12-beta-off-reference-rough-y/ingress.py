"""A true second rough size-five receiver off all four reference roots."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'erk12-beta-released-five-fourth-hole'))
from scalar import *
from fractions import Fraction as RF
X0=Q(3,20)
E0=Q(1,2)
D0=Q(1,10);D1=Q(1,3)
def cf(a):return F(str(a))
def ur(v):return [RF(str(F(v).a[i]))for i in range(3)]
def ingress():
    H=P(X)*J
    L=V.diff().eval(X0)*U-U.diff().eval(X0)*V
    M=(H.eval(X0)*L-L.eval(X0)*H).exquo(P(X*(X-X0))).monic()
    assert M==P(X**3+Q(84383,24015)*X**2-Q(386611,96060)*X+Q(1274,1601))
    assert M.is_irreducible and M.gcd(H).degree()==M.gcd(L.diff()).degree()==0
    alg.MOD=FP([FQ(str(v))for v in co(M)])
    y=F(FP([0,1]));x=cf(X0);e=cf(E0)
    assert pe(H,x)and pe(H,y)and pe(L.diff(),y)and pe(L,x)
    assert pe(H,x)*pe(L,y)==pe(L,x)*pe(H,y)
    qM=[RF(str(v))for v in co(M)]
    ir=[bracket(qM,RF(a),RF(b),180)for a,b in [('-4.46','-4.45'),('.262','.263'),('.680','.682')]]
    assert all(pol(ur(pe(H,y)),r).sign()and pol(ur(pe(L.diff(),y)),r).sign()for r in ir)
    AA=[[cf(Q(v)*E0)for v in rr.split()]for rr in rows]
    BB=[cf(Q(v)*E0)for v in weights.split()]
    old=shape(AA,T6)
    assert all(eq(BB,tau)==e**size(t)/size(t)for t,tau in old.items())
    AA.append(rect([old[t]for t in T4],[x**size(t)/size(t)for t in T4],6,F,True))
    G=shape(AA,T5);assert rank(list(G.values()))==8
    d=[eq(AA[7],old[t])-x**size(t)/size(t)for t in T5]
    assert any(d)and all(not v for t,v in zip(T5,d,strict=True)if size(t)<=4)
    s0=pe(H,y)/pe(H,x)
    assert s0
    AA.append(rect(list(G.values()),[y**size(t)/size(t)+s0*v for t,v in zip(T5,d,strict=True)],8,F,True))
    assert AA[8][7]
    actual=shape(AA,T5);A5=list(actual.values())
    assert [rank([v[:k]for v in A5])for k in (7,8,9)]==[7,8,9]
    assert [eq(AA[8],t0[:8])-y**size(t)/size(t)for t,t0 in actual.items()]==[s0*v for v in d]
    eta=[a/pe(H,x)for a in d]
    tap=[rect(A5,[cf(Q(1,j))if size(t)==j else F(0)for t in T5],9,F,True)for j in range(1,6)]
    tap.append(rect(A5,eta,9,F,True))
    def decoder(c):
        return [sum(v*c**(j+1)for j,v in enumerate(vv[:5]))+vv[5]*pe(H,c)for vv in zip(*tap,strict=True)]
    assert decoder(x)==AA[7]+[F(0)]*2 and decoder(y)==AA[8]+[F(0)]
    A=list(AA)+[BB+[F(0)]*2]
    for v in [D0,D1]:
        q=cf(v);A.append(decoder(q)+[F(0)]*(len(A)-9))
    G6=shape(A,T6)
    assert [rank([f[:n]for f in G6.values()])for n in range(9,13)]==[9,10,11,12]
    te=rect(A5,[-f[9]for f in shape(A,T5).values()],9,F,True)+[F(1)]
    assert all(not eq(te,f[:10])for t,f in G6.items()if size(t)<=5)
    q=next(t for t,f in G6.items()if eq(te,f[:10]))
    assert size(q)==6
    assert all(pol(ur(AA[8][7]),r).sign()for r in ir)
    for j,r in enumerate(ir):
        log('Real branch',j,'y=',r.show(),'H(y)=',pol(ur(pe(H,y)),r).show(),
            'true y→x=',pol(ur(AA[8][7]),r).show(),'shared defect ratio=',pol(ur(s0),r).show())
    log('Actual width 7/8/9 through-five ranks, 9/10/11/12 through-six ranks, both physical rough reads, e null with true witness',q)
    return dict(A=AA,B=BB,x=x,y=y,e=e,M=M,I=ir,H=H,eta=eta,decoder=decoder,etap=te,w=q)
def atom(ing):
    x,y,e=ing['x'],ing['y'],ing['e']
    rho=nod([F(0),x,y])
    qe=cf(Q(64,525))
    psi=lambda u:ell(u)-qe*pol(u,e)
    mm=[psi([F(0)]*j+rho)for j in range(7)]
    D=[mm[j:j+4]for j in range(4)]
    a=sol(D,[F(0)]*3+[F(1)])
    RF0=mul(rho,a)
    assert len(RF0)<=7
    assert [psi([F(0)]*j+RF0)for j in range(4)]==[F(0)]*3+[F(1)]
    assert all(not pol(RF0,q)for q in [F(0),x,y])
    log('Four independent actual reference moment columns; real e may use its causal degree-six pulse (0,0,0,1).')
    return RF0,mm
if __name__=='__main__':atom(ingress())
