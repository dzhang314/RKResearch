#!/usr/bin/env python3
"""Held R0 actual old-square coefficient certificate; no clock search."""
from hashlib import sha256
from pathlib import Path
import resource
resource.setrlimit(resource.RLIMIT_CPU, (2, 3))
resource.setrlimit(resource.RLIMIT_AS, (128 << 20, 128 << 20))
p = 61

def helper():
    path=Path(__file__).resolve().parent.parent/"erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-nonzero-affine-literal-quartic-reciprocal-integrality-p61"/"replay.py"
    with path.open("rb") as f:
        b=f.read(8193)
    assert len(b)<=8192
    assert sha256(b).hexdigest()=="0901c3fd2f051ee26b1f40082d33c893b114ceb120506a6b1e54b1e199aa6113"
    s=b.decode("utf-8")
    a,b="p = 61\n","\ndef main():\n"
    assert s.count(a)==s.count(b)==1
    g={}
    exec(compile(s[s.index(a):s.index(b)],str(path),"exec"),g)
    return [g[n] for n in ("P","iv","d5","solve")]

def main():
    P,iv,d5,solve=helper()
    t=7
    A,B=d5(2*t)%p,d5(t)%p
    hq=(4752*t**5-5280*t**4+1800*t**3-240*t*t+1)%p
    hh=(2+(3-40*t)*2-2*hq*4-528*t**5*8)%p
    ustar=hh*iv(2)%p
    g=2112*t**5*iv(A)%p
    zeta=((3-40*t+2-3*ustar)+A*(g-11))*iv(2*ustar)%p
    b=(1-2*zeta)*iv(1-zeta)%p
    chi=(1+3*iv(b))%p
    delta=(2*zeta-2*chi*iv(3)-6+14*iv(3))%p
    ell2=ustar*iv(delta)%p
    assert (A,B,ustar,g,zeta,b,chi,delta,ell2)==(42,0,1,58,55,28,12,60,60)

    alpha,theta=b*iv(2)%p,b*ustar*iv(4)%p
    vsmall=(2*alpha**2+alpha*(2+b)*iv(1-2*zeta))%p
    vbig=(-4*theta+ustar*(2+b))%p
    assert (alpha,theta,vsmall,vbig)==(14,7,2,2)
    rhs=P((8*(2+b)*iv(ustar),2*ustar*(4+2*b)))
    c1=P((4*(2+b)*iv(ustar)**2,4+2*b))
    c2=P((2*(2+b)*iv(3*ustar),0))
    assert (c1.a,c2.a,rhs.a)==((59,60),(20,),(57,59))
    K,u0=solve(c1,c2,rhs,20)
    assert (K,u0)==(2,0)
    mq2=-(3*K*(alpha+1))*iv(2*(alpha+1))%p
    assert mq2==58

    X=P((0,1))
    f=X**2*(2-X)
    Q=T=X*(X-2)
    P0=-4*d5(t*X)/(3*A)
    Norig=(12*P0+X**3*(3*X**2-15*X+20)).quo(X-2)
    J=4*X/A        # r^2 J1
    rd=4*(X-1)/A  # r^2 D
    rm=(X-1)*(X-2)/(3*A)
    L=b*(4*(zeta*(X-2)-chi*(X-1))+4)/5   # pi Lc / r
    Mp=4*(X-1)/5
    KV=((X-1)*Q).quo(X-2)/(3*ustar)  # r^2 KV
    C0=2*X*(X-2)+12*ell2*KV
    Ep=J*Mp  # r^2 Ep
    LB=(4*ell2*X**2*rd/ustar-C0*J).quo(T)
    assert (L.a,Ep.a,LB.a)==((11,36),(0,22,39),(0,55))
    B10=3*(-2)*Ep+L*LB              # r B10
    assert B10==38*X*(X-2)

    I=rd*L
    N=-6*f*T+L*Norig
    WI=P0*I-rm*N
    assert (I(2),WI(2))==(5,34)     # units for the actual r-ideal derivative
    R=f+(X-1)*(Q*mq2-3*K*X)/(3*ustar)
    assert R==X**2*(3-2*X)
    def diff(a):
        return P(i*a[i] for i in range(1,len(a.a)))
    M0=N*R+(-3*X)*WI
    M1=(X-2)*WI
    assert M0(2)==M1(2)==0
    assert (diff(M0)(2),diff(M1)(2))==(46,34)
    U=(-diff(M0)(2))*iv(diff(M1)(2))%p
    assert U==13
    sq=-I*(M0+U*M1)
    cut=sq.quo((X-1)*Q*T)
    assert (cut(0),cut(2))==(17,21)
    print("R0 exact old scale rows (-2,20;-4),(-1,0;-2); det 20, K=2, M/r^2=-3")
    print("r B10 =38 X(X-2); old-cut derivative fixes u/r^2=13; true cut (17,21)")
    print("EMPTY paid p61 tbar=7, rbar=0 chart")

if __name__=="__main__":
    main()
