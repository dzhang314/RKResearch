"""Outward existence and separate same-fibre second-clock exclusion."""
from complement import *

CENT=[
 '0.65548460788588770182356738512752684076656548478347321501104991116047419811034970670213661725316984',
 '4.4963810569573229137667293659038259479457435298122163163839324134778323366769749404961366172523516',
]
def verify():
    ct=list(map(QF,CENT));rad=QF(1,2**215)
    B=[I(c-rad,c+rad)for c in ct]
    jet=lambda pt:gate(AD(pt[0],[1,0,0]),AD(pt[1],[0,1,0]),AD)
    fv=jet(ct);fp=jet(B)
    mag=lambda t:max(abs(t.lo),abs(t.hi))
    aa,ab=map(mid,fv[0].g[:2]);ba,bb=map(mid,fv[1].g[:2])
    den=aa*bb-ab*ba
    assert den
    M=[[bb/den,-ab/den],[-ba/den,aa/den]]
    step=max(mag(dot(u,[f.v for f in fv]))for u in M)
    gain=max(sum(mag(int(i==k)-sum(u*f.g[k]for u,f in zip(j,fp,strict=True)))for k in range(2))
             for i,j in enumerate(M))
    assert step<rad/4 and gain<QF(1,4)
    S=gate(*B,I.box,True)
    x,y,z,e,d,k,H,J,F,P,W=[S[a]for a in ('x','y','z','e','d','k','H','J','F','P','W')]
    for a in ('D','disc'):assert S[a].sign()
    assert all(contains0(a)for a in S['rawF'][3:])
    assert all((k-j).sign()for j in range(-1,6))
    assert ev(J,d).sign()and ev(J,I(1)).sign()
    rr=[bracket(jq(EE),QF(a,10000),QF(b,10000),245)
        for a,b in [(546,548),(1933,1935),(6314,6316),(8360,8362),(9672,9675)]]
    assert all((a-b).sign()for i,a in enumerate([I(0),e,x,y,z,d,*rr])for b in [I(0),e,x,y,z,d,*rr][:i])
    assert all(ev(F,v).sign()for v in [I(0),e,x,y,z,d,*rr])
    assert (F[1]*F[1]-4*F[0]).sign()
    assert all(ev(P,r).sign()and ev(W,r).sign()and ev(deriv(J),r).sign()for r in rr)
    assert ev(W,I(0)).sign()and ev(W,e).sign()
    S['refs']=rr
    h0=mul([QF(0),-EE,QF(1)],jq(EE))
    assert all(sum(w/(i+j+1)for i,w in enumerate(h0))==0 for j in range(5))
    print("Exact complementary contraction, displacement/radius, gain",float(step/rad),float(gain),flush=True)
    print("Guarded y,z,d,k",(y.show(),z.show(),d.show(),k.show()),flush=True)
    return S


def check_first(S):
    """Independent cardinal uptake on the four actual V7 prefix-zero modes."""
    d,x,y,z,e,J,H,F,W,rr=[S[k]for k in ('d','x','y','z','e','J','H','F','W','refs')]
    Z=nod([I(0),x,y,z,e])
    L0=[I(0)]*5
    refs=[]
    for i,a in enumerate(rr):
        Li=xy(nod([u for j,u in enumerate(rr)if i!=j]),1/ev(deriv(J),a))
        m=ev(W,a)*ev(Z,a)/(ev(deriv(H),a)*ev(F,a))
        assert m.sign()
        L0=add(L0,xy(Li,ev(Li,d)/m))
        refs.append(m)
    P=int0(xy(L0,-1))
    P[0]=-ev(P,I(1))
    data=[m*ev(P,a)for a,m in zip(rr,refs,strict=True)]
    theta=ev(deriv(J),rr[0])*data[0]
    assert theta.sign()
    assert all(contains0(v*ev(deriv(J),a)-theta)for a,v in zip(rr,data,strict=True))
    for j in range(4):
        assert contains0(sum(v*a**j for a,v in zip(rr,data,strict=True)))
    print("Separate first-new-clock exact target: four true V7 prefix-zero reference modes.",flush=True)


if __name__=='__main__':
    S=verify()
    check_first(S)
