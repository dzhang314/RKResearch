"""A radical-free global-to-local fourth marker matching gate."""
from pathlib import Path
import sys
P=Path(__file__).resolve().parent.parent/'dirk14-seven-old-separated-zero-pair-narrow-direct'
sys.path.insert(0,str(P))
from chart import build,q
from fourth_h import derive
from flint import fmpq_mat,fmpq_poly
from sympy.polys.fields import field
from sympy import QQ

def coeff(y,z):
    K=y*y-6*y*z+z*z
    T=y*y+z*z
    P=y*z
    d=(y-1)*(y-3*z)*K
    R=[P*P*(y+z)/d,-2*P*(y-z)**2/d,(y-z)**2*(y+z)/(4*d)]
    A=2*P*(y-z)**2*(y+z)/(3*(y-1)*(y-3*z)**2*(3*y-z)*K)
    B=[P*(y+z)*(19*T-50*P)/(6*(y-3*z)*(3*y-z)*K),
       -(T-14*P)/(4*(y-3*z)*(3*y-z))]
    C=[-P*(y-1)*(y+z)*(11*T-34*P)/(3*(3*y-z)*K),
       -(y-1)*(y-z)**2/(3*y-z)]
    return R,A,B,C

def verify_coeff():
    F,y,z=field("y,z",QQ)
    R,A,B,C=coeff(y,z)
    Rs,As,Bs,Cs,_=derive()
    assert list(Rs[(i,)]for i in range(3))==R and As[(0,)]==A
    assert list(Bs[(i,)]for i in range(2))==B and list(Cs[(i,)]for i in range(2))==C

def match(params):
    y,z,u1,u2,u3=params
    e,D=build(*params,q(0),q(1),bool)
    K,v,M,H,u,dd,kap,R,sol,rho,P,Ut=D
    x=(1+u)/2
    y0,z0,v0=[w/x for w in (y,z,v)]
    Rt,A,B,C=coeff(y0,z0)
    T=fmpq_poly([1/(2*x),1/(2*x)])
    U=fmpq_poly([0,1])
    phi=(T-y0)*(T-z0)*(T-v0)
    ev=lambda s:sum((T**i*c for i,c in enumerate(s)),fmpq_poly())
    W=(U-u)*fmpq_poly(kap)
    L=fmpq_poly(M)
    De=(x**3*W*phi)%L
    Nu=(fmpq_poly(R)-x**3*W*ev(Rt))%L
    assert L.gcd(De).degree()==0
    g=(A*De*De+ev(B)*Nu*De-ev(C)*Nu*Nu)%L
    cols=[(U**j*g)%L for j in range(3)]
    det=fmpq_mat([[c[i]for c in cols]for i in range(3)]).det()
    assert det and L.gcd(g).degree()==0
    assert L(-q(1,7))==0 and g(-q(1,7))
    print("Exact fourth-cofactor matching remainder degree",g.degree(),
          "; the three-root multiplication determinant is nonzero at narrow seed.",flush=True)
    print("No choice of which one of the remaining cubic sites goes fourth-last matches the global cofactor at this seed.",flush=True)

if __name__=="__main__":
    verify_coeff()
    match((q(1,3),q(2,3),q(5,9),q(-5,9),q(0)))
