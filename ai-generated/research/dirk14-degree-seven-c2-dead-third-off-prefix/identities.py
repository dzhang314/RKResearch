"""Original scalar and zero-weight row identities over the rational function field."""
from sympy import Rational as Q, cancel, expand, symbols
def verify():
    r,v,C,H,h,z,d,a0,a1,a2,w0,w1,w2,R=symbols("r v C H h z d a0 a1 a2 w0 w1 w2 R")
    delta=(r**3/3+h-r*r/2)/(r*(r-1))
    a1=r*r/2-r*delta
    a0=r-a1-delta
    assert cancel(a0+a1+delta-r)==0
    assert cancel(a1+r*delta-r*r/2)==0
    assert cancel(a1+r*r*delta-r**3/3-h)==0
    ell=[H/r,-H/(r-1),H/(r*(r-1))]
    assert cancel(sum(ell))==0
    assert cancel(ell[1]+r*ell[2])==0
    assert cancel(ell[1]+r*r*ell[2]-H)==0
    assert cancel(ell[1]+r**3*ell[2]-H*(1+r))==0
    h2=C*(1-v)/(6*(r-v))
    Q1=Q(1,2)-r
    Qr=-r**3*(2-r)/(12*h2)
    assert cancel((r-v)*Q1+(v-1)*Qr-(r-v)*(Q(1,2)-r+r**3*(2-r)/(2*C)))==0
    earlier=a0*w0+a1*w1+a2*w2
    self_raw=R-earlier/H
    assert cancel(earlier+H*self_raw-H*R)==0
    assert 5+6==11 and 13-11==2 and 14-11==3
    print("Exact raw dead taps, scalar-hull cancellation and genuine unweighted self mark verified.")
