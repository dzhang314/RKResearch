"""Actual silent8, S=(X-rho)L4 and T=(X-rho)Q, with no continuation at rho."""
from star_model import *
L5=(Q(-1,252),Q(5,42),Q(-5,6),Q(20,9),Q(-5,2),Q(1))
@lru_cache(None)
def model(front):
    A,B,m=map(red,(2+2*t,2-2*t,zero) if front=='star' else (2+2*t,3+4*t,(1+6*t)/2))
    ha,hb=map(red,((A-1)/2,(B-1-m)/2))
    a,b=g*A,g*B
    x=1-g;c=red(x-g*u);d=red(2*c-x);k=red(1+2*u-u*u)
    l4=ev(L4,s)
    la,lb,lc,lx=[at(l4,4,z) for z in (a,b,c,x)]
    V=red((b-s)*la*inv_constant(ha)+(s-a)*lb*inv_constant(hb))
    assert V.degrees()[4]==1
    H4=ev([red(v*inv_constant(red(-Q(4,3)+2*(A+B)-2*A*B))) for v in
            (A*B,-A-B-A*B,1+(A+B)/2,-Q(1,3))],s)
    gamma=red(2*lc*at(V,4,x)-k*lx*at(V,4,c))
    H=quo(red((b-a)*at(l4,4,g*s)-at(V,4,g*s)*H4),red((s-A)*(s-B)),4)
    print(front,'true terminal and fourth bidegrees gamma,y',gamma.degrees()[2:],H.degrees()[2:],flush=True)
    return gamma,H,V,(A,B,m,ha,hb,a,b,c,x,d,k,H4)
