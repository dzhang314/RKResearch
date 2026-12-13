#!/usr/bin/env python3
"""Held p61 R2: fixed first coefficient difference of two physical receivers."""
from hashlib import sha256
from pathlib import Path
import resource
resource.setrlimit(resource.RLIMIT_CPU,(2,3))
resource.setrlimit(resource.RLIMIT_AS,(128 << 20,128 << 20))
p=61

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
    rmod=lambda x:x%p
    X=P((0,1))
    t=7
    A,B=d5(2*t)%p,d5(t)%p
    hq=(4752*t**5-5280*t**4+1800*t**3-240*t*t+1)%p
    hmid=(3-40*t)%p
    hquad=(-2*(hq+528*t**5))%p
    h0=(2+2*hmid+4*hquad)%p
    h1=(-hmid-4*hquad)%p
    us=h0*iv(2)%p
    g=2112*t**5*iv(A)%p
    assert (A,B,h0,h1,us,g)==(42,0,2,28,1,58)

    # First jets in the exact s=2-r normalization, then reduction at 61.
    j0,j1=(-4)*iv(h0)%p,(2*iv(h0)+4*h1*iv(h0)**2)%p  # j/s
    Q0,Q1=4,(-4-4*h1*iv(h0))%p
    e1=(j0-Q1)*iv(2)%p
    a0=h0*iv(A)%p                       # s*a
    a1=(h1+h0)*iv(A)%p
    th0=8*iv(3)%p
    pi0=2*iv(3*us)%p
    zs0=5*iv(2)%p
    ds0=a0*(1-zs0)%p
    c0=ds0*pi0%p
    zc1=c0*iv(2*a0)%p                  # (gamma/4-2*zeta)/s
    zs1=((-8*e1+3*j0)*iv(4)-zc1)*iv(2)%p
    ds1=(a1*(1-zs0)-a0*zs1+g-3)%p
    nn1=(a0*(zc1-2*zs1+zs0)+a1*(1-2*zs0)+5+g)%p
    th1=(nn1-th0*ds1)*iv(ds0)%p
    pi1=th1                            # s*xi=1 exactly in the residue series
    J0,J1=j0*iv(pi0)%p,(j1-j0*iv(pi0)*pi1)*iv(pi0)%p
    chi0=(1-3*J0*iv(2))%p
    chi1=(-3*J1*iv(2))%p
    Phi0=(2*zs0-2*chi0*iv(3)+14*iv(3))%p
    Phi1=(2*zs1-2*chi1*iv(3)-3*e1+3*j0*iv(2))%p
    ell0,ell1=Q0*iv(Phi0)%p,(Q1-Q0*iv(Phi0)*Phi1)*iv(Phi0)%p
    assert (j0,j1,e1,Q1,a0,a1,c0,ds0,th0,pi0,zs1,th1)==(-2%p,29,29,1,32,53,29,13,23,21,1,58)
    assert (chi0,chi1,Phi0,Phi1,ell0,ell1)==(36,16,6,3,21,10)

    # Constant- and X-linear reads for the genuine small-receiver alternate head.
    D00,D01=(-a0)%p,(-a1-5-g)%p          # sD(0)
    M00,M01=(-4*iv(5)+2*ell0)%p,2*ell1%p
    Mx=(4*iv(5)-ell0)%p
    Ca0=D00*M00%p                      # sC+(0)
    Ca1=(D00*M01+D01*M00)%p             # sC0(0)=O(s^2)
    Cax=a0*(M00-Mx)%p
    ar0,ar1=2*a0%p,(2*a1-a0)%p
    LB0=(2*J0*ar0*iv(Phi0))%p          # sLB(0)=2(j/pi)(s ar)/Phi
    LB1=((2*(J1*ar0+J0*ar1)-LB0*Phi1)*iv(Phi0))%p
    K0=LB0*iv(Ca0)%p
    Kc=(LB1-K0*Ca1)*iv(Ca0)%p
    Kx=-K0*Cax*iv(Ca0)%p               # lead sLB is constant in X
    assert (Ca0,Ca1,LB0,LB1,K0,Kc,Kx)==(48,22,58,49,19,19,60)

    f=X**2*(2-X)
    P0=-4*d5(t*X)/(3*A)
    N0=(12*P0+X**3*(3*X**2-15*X+20)).quo(X-2)
    T=X*(X-th0)
    Q=X**2
    D=a0*(X-1)
    M=4*(X-1)/5-ell0*(X-2)
    KV=(14-3*X**2-3*X)/12+((X-1)*((3*X-7)*Q0+Q)).quo(X-2)/(3*Q0)
    C0=2*X*(X-2)+12*ell0*KV
    J=a0*(X-2)
    Ep=J*M                             # sEp
    LB=(4*ell0*X**2*D/Q0-C0*J).quo(T) # sLB
    assert LB==-2*a0 and C0.a==(0,23,21)
    L=pi0*((4*(zs0*(X-2)-chi0*(X-1))+22)/5)
    B10=3*j0*Ep+L*LB
    assert B10==11*X*(X-2)
    B01=(2*j0*ar0*(-e1-3*j0*iv(2)-2*zc1)*iv(5*Phi0))%p
    aa,bb=pi0*iv(th0)%p,-B01*iv(B10[1])%p
    assert (B01,aa,bb)==(10,46,6)

    # The old small divided row and the finite old receiver.
    wv=(14-3*X**2-3*X)/12
    wlit=-X**3*(3*X**2-15*X+20)/12
    Bs=(X-1)*Q
    alpha=aa
    vs0=N0(0)*iv(D00)%p
    a10=(-j0*(21*iv(2)+3*iv(2))*iv(3*Q0))%p
    a20=(-j0*iv(3*Q0)-5*alpha*iv(3))%p
    oldp=(2*a10%p,2*a20%p,vs0*(2+4*iv(Q0))%p)
    L1,L2=-3*X/2,X-2
    wfrac=wlit(th0)*iv(Bs(th0))%p
    oldq=(L1(th0)*wfrac%p,L2(th0)*wfrac%p,0)
    assert oldp==(4,30,12) and oldq==(59,41,0)
    k,u=solve(P((oldp[0],oldq[0])),P((oldp[1],oldq[1])),P((oldp[2],0)),41)
    assert (k,u)==(12,11)

    # Compare the *coefficients* of s in the already divided rows, variable beta.
    v1c=(-vs0*D01)*iv(D00)%p
    v1x=(N0[1]-vs0*a0)*iv(D00)%p
    lam0=vs0*iv(-j0)%p
    l1c=(v1c-lam0*(-j1))*iv(-j0)%p
    l1x=(v1x-lam0*(e1+j0))*iv(-j0)%p
    l1xx=(-2+lam0)*iv(-j0)%p
    assert (vs0,v1c,v1x,lam0,l1c,l1x,l1xx)==(4,16,56,2,37,1,0)
    E0x=(v1x*(lam0+4*iv(Q0))+vs0*l1x)%p

    c10=15*iv(2)+3
    a1=j0*(c10+3*iv(2))*iv(Q0)%p
    b1=(-e1*c10*iv(Q0)+3*Q1*iv(Q0)**2)%p
    E1x=(lam0*(a1-b1)*iv(3)+l1x*a10
         +(-3)*iv(2)*K0*iv(6)*pi0)%p
    E1xx=((3+2*c10)*iv(3*Q0)+lam0*(-9)*iv(4)
          +(-3)*iv(2)*K0*iv(6)*(-th0))%p

    A20=-j0*iv(3*Q0)%p
    A2x=(-5)*iv(3)%p
    A21=(j0+e1)*iv(3*Q0)%p
    EW2x=(K0*th1+Kc*th0-Kx*pi0+K0*pi0)*iv(3)%p
    EW2xx=(-K0+Kx*th0-K0*th0)*iv(3)%p
    E2x=(lam0*A21+l1x*A20+l1c*A2x+EW2x)%p
    E2xx=(2*iv(3*Q0)+lam0*7*iv(6)+l1x*A2x+EW2xx)%p
    assert (E0x,E1x,E1xx,E2x,E2xx)==(50,48,0,47,14)
    jety=(E0x-k*E1x-u*E2x)%p
    jety2=(-k*E1xx-u*E2xx)%p
    diff=(jety*(bb-aa)+jety2*(bb*bb-aa*aa))%p
    assert (jety,jety2,diff)==(55,29,5)

    # The separate receiver residue 2, using the actual alternate head square.
    I=D*M
    N=f*C0+ell0*(X-1)*X**4+M*N0
    rm=(X-1)*(X-2)*(a0*iv(12))
    WS=P0*I-rm*N
    qs=k*L1+u*L2
    S2=(-qs*I*WS)(2)
    assert (I(2),WS(2),S2)==(50,35,48)
    print("R2 old divided rows (4,30;12),(59,41;0); det 41; true B10=11X(X-2)")
    print("Y residue 2: alternate-head undivided square 48")
    print("Y residue 0: first actual divided-row difference 5, slopes Y/s=6 old/s=46")
    print("EMPTY paid p61 tbar=7, rbar=2 chart")

if __name__=="__main__":
    main()
