"""Exact real scalar hull and early/late shared label for the 7+13 fold."""
from flint import fmpq as q, fmpq_poly, fmpq_mat

Y=fmpq_poly([0,1])
I=lambda p:sum((v/(2*j+1)for j,v in enumerate(p.coeffs())),q(0))
s0=q(5,9),q(3,11),q(1,3)

def fixture():
    a,b,c=(u*u for u in s0)
    P0=(Y-a)*(Y-b)*(Y-c)
    D=I(Y*(Y-1)*P0)
    assert D
    delta=I(Y*Y*(Y-1)*P0)/D
    assert delta==q(965,1287) and 0<delta<1
    F=(Y-b)*(Y-c)*(Y-delta)
    m=I(Y*(1-Y)*(Y-a))
    J0=-(Y-1)**2*(2*Y+1-3*a)/12
    l=-I(F*J0)
    assert l
    u=I(F)*m/l
    assert u==q(5902,70455) and -1<u<1
    assert not (I(F)*m+u*I(F*J0))
    assert len(set([a,b,c,delta,q(1,25),q(9,25),q(3,5)]))==7
    assert u not in [0,q(1,5),q(3,5)] and u*u not in [a,b,c,delta,q(3,5)]
    restore=[Y*(Y-1)*(Y**i-q(6,(i+2)*(i+3)))for i in range(1,4)]
    M=fmpq_mat([[p(x)for x in [q(1,5),q(2,5),(1-u)/2]]for p in restore])
    assert M.det()
    H=Y*(Y**2-1)*(Y**2-a)*(Y**2-b)*(Y**2-c)*(Y**2-delta)
    assert H.degree()==11 and H.gcd(H.derivative()).degree()==0
    moment=lambda n:q(1,n+1) if not n%2 else q(0)
    assert all(not sum((v*moment(i+j)for i,v in enumerate(H.coeffs())),q(0))for j in range(3))
    wh=sum((c0*sum((moment(j)*Y**(i-j-1)for j in range(i)),fmpq_poly())
            for i,c0 in enumerate(H.coeffs())if i),fmpq_poly())
    assert H.gcd(wh).degree()==0
    return delta,u
