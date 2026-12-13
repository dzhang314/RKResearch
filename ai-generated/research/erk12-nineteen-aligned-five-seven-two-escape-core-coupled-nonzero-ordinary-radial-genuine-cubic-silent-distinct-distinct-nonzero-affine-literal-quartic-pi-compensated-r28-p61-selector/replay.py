#!/usr/bin/env python3
"""Held one R28 residue: actual pi compensation, no prior support sweep."""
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
    env={}
    exec(compile(s[s.index(a):s.index(b)],str(path),"exec"),env)
    return [env[n] for n in ("P","iv","d5","solve","irreducible_monic_quadratic")]

def main():
    P,iv,d5,solve,irreducible=helper()
    X=P((0,1))
    r,t=28,7
    A,B=d5(2*t)%p,d5(t)%p
    fr=r*r*(2-r)%p
    f=X**2*(2-X)
    hq=(4752*t**5-5280*t**4+1800*t**3-240*t*t+1)%p
    H0=2+(3-40*t)*X-2*hq*X**2-528*t**5*X**3
    kap=H0(r)*iv(3*A*fr)%p
    H=H0-3*A*kap*f
    h2=H[3]
    assert (A,B,fr,kap,h2)==(42,0,51,41,43)
    Q=H.quo(X-r)/h2
    j,e,Q2=Q[0],-Q[1]%p,Q(2)
    xi,gamma=(e-2)*iv(j)%p,(20-8*e+3*j)%p
    a=4*h2*iv(A)%p
    ar=a*r%p
    J=a*(X-r)
    D=-3*X-5+12*kap*(X-1)
    m=(X-1)/3+kap*(X-1)*(X-2)
    P0=-4*d5(t*X)/(3*A)
    zeta=-(D(2)+a*gamma*(xi*r-1)*iv(4))*iv(ar*(1-2*xi))%p
    c,d=ar*(gamma*iv(4)-2*zeta)%p,(D[1]-a*zeta)%p
    assert (j,e,Q2,xi,gamma,a,ar,zeta,c,d)==(23,41,6,7,5,7,13,54,0,50)
    Zp=(zeta*iv(2)+d*iv(ar))%p
    Z2=2*zeta%p
    V0,V2=-j*iv(2*Zp)%p,2*Q2*iv(Z2)%p
    W0,W2=(P0(0)-m(0)*V0)%p,(P0(2)-m(2)*V2)%p
    assert (Zp,Z2,V0,W0,V2,W2)==(59,47,21,55,34,28)

    R0=f-4*(X-1)*Q/Q2
    C1=P(15)/2+P(3*(4-e))/Q2
    R1=(X-1)*(-3*(3*X-1)/2+(Q*C1-3*(X+2-e))/Q2)/3
    R2=(X-1)*(3*X-7+Q/Q2)/3
    L1,L2=-3*X/2,X-2
    rhs=P((V0*(V0-R0(0)),V2*(V2-R0(2))))
    u1=P((V0*R1(0)+L1(0)*W0,V2*R1(2)+L1(2)*W2))
    u2=P((V0*R2(0)+L2(0)*W0,V2*R2(2)+L2(2)*W2))
    assert (rhs.a,u1.a,u2.a)==((58,11),(16,38),(24,))
    k,u=solve(u1,u2,rhs,3)
    assert (k,u)==(34,56)
    R,q=R0+k*R1+u*R2,k*L1+u*L2

    # The constant-in-pi terms cancel as a polynomial before reducing.
    T=X*(X-2)
    elP=Q2*iv(j)%p
    KV=(14-3*X**2-3*X)/12+((X-1)*((3*X-7)*Q2+Q)).quo(X-2)/(3*Q2)
    LB0=-2*J
    LB1=(elP*(4*X**2*D/Q2-12*KV*J)+2*(1-xi*X)*J).quo(T)
    L0=(4*zeta*(X-2)+gamma+2-e-4*(X-1))/5
    L=6*j*(X-1)/5
    assert 3*j*(4*(X-1)/5)*J+L*LB0==0
    B10=3*j*elP*(4*X**2/Q2-J*(X-2))+L*LB1+L0*LB0
    assert (elP,KV.a,LB1.a,L0.a,B10.a)==(48,(43,7,32),(53,23),(54,18),(10,50,37))
    b=B10/B10[2]
    assert b.a==(25,3,1)
    irreducible(b,31)
    I=3*j*T+D*L
    N=f*I+L*(X-1)*Q*J
    assert [(v%b).a for v in (P0,m,q,R,I,N)]==[(30,5),(53,39),(10,5),(16,41),(5,16),(52,35)]
    S=N**2-N*I*R-q*I*(P0*I-m*N)
    assert (S%b).a==(44,37)
    print("R28 Z(p_small)/pi=59 and Z(p_large)=47; original old determinant 3, k/u=34/56")
    print("true B10/pi (10,50,37), irreducible discriminant 31; undivided square (44,37)")
    print("EMPTY paid p61 tbar=7, rbar=28 chart")

if __name__=="__main__":
    main()
