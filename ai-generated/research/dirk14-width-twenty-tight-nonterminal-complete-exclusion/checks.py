import sys
from pathlib import Path
import importlib.util
import sympy as s

# The pinned exact fourth-row model constructs true scalar and marked
# residuals without discarding the original interpolation denominators.
root=Path(sys.argv[2])
spec=importlib.util.spec_from_file_location("guarded_fourth",
    root/"dirk14-width-twenty-tight-fourth-moving-cubic-radau-reduction"/"checks.py")
old=importlib.util.module_from_spec(spec)
spec.loader.exec_module(old)
r,q,d,x,S,T=old.r,old.q,old.d,old.x,old.S,old.T
P5=old.P5


def chronology(mode):
    z=s.Symbol("z")
    if mode=="standard":
        p=(x-1)*(x-z)
        J=lambda p,t:s.integrate(p,(x,0,t))
        vals=[s.expand(J(x**j*p,z)*(j+1)*(j+2)*(j+3)) for j in (0,1)]
        coeffs=[s.expand(J(x**j*p,1)*(j+1)*(j+2)*(j+3)) for j in (0,1)]
    else:
        # Integrate the coefficients directly at both endpoints.
        p=s.Poly((x-1)*(x-z),x)
        def J1(j,t):
            return sum(a*t**(i[0]+j+1)/(i[0]+j+1) for i,a in p.terms())
        vals=[s.expand(J1(j,z)*(j+1)*(j+2)*(j+3)) for j in (0,1)]
        coeffs=[s.expand(J1(j,1)*(j+1)*(j+2)*(j+3)) for j in (0,1)]
    old.eq(vals[0],z*z*(3-z));old.eq(vals[1],z**3*(4-2*z))
    old.eq(coeffs[0],3*z-1);old.eq(coeffs[1],4*z-2)
    old.eq(vals[0]*coeffs[1]-vals[1]*coeffs[0],6*z*z*(z-1)**3)
    old.eq(coeffs[0].subs(z,0),-1)
    print("second exterior before fourth ghost: exact two-polynomial integration minor and origin guard")


def interposed(mode):
    c,H3,V4,D,N,R1,R2=old.model(mode,True)
    D4=(27-5*r)/12
    reduced=old.red((R2-c*R1).subs(S,N/D))
    norm=(9*d*d-24*d+10)**2
    core=s.factor(-3*reduced*norm/(d*d*(d-1)))
    want=(135*r-549)*(d-c)**3*(d-r)*(d-D4)**2
    assert s.rem(s.expand(core-want),P5,r)==0
    # The factorization is polynomial modulo P5, not an assumption
    # that the introduced norm is nonzero at a true specialization.
    for v in (135*r-549,D4,D4-1,D4-r,D4-c):
        old.eq(s.gcd(old.raw(v)[0],P5),1)
    # Use the original D, N, H3, R1, R2 before final rational reduction
    # in d. In fact the displayed norm vanishes at the surviving d.
    old.eq(old.red(norm.subs(d,D4)))
    sd=old.red((N/D).subs(d,D4))
    old.eq(sd,-4*(65*r-311)/729)
    old.eq(old.red(D.subs(d,D4)),4*(4*r-1)/5)
    old.eq(s.gcd(4*r-1,P5),1)
    actual1=old.red(R1.subs(S,sd).subs(d,D4))
    actual2=old.red(R2.subs(S,sd).subs(d,D4))
    old.eq(actual1,-25*(15*r+13)/6561)
    old.eq(actual2,-5*(3205*r-13707)/39366)
    diff=old.red(actual2-c*actual1)
    old.eq(diff,160*(5*r+213)/19683)
    old.eq(s.gcd(15*r+13,P5),1)
    old.eq(s.gcd(5*r+213,P5),1)
    old.eq(old.red(H3.subs(S,sd).subs(d,D4).subs(x,c)),5*(3*r-5)/8)
    old.eq(s.gcd(3*r-5,P5),1)
    print("both fourth placements: guarded candidate then original nonzero residual at the norm root")


if __name__=="__main__":
    mode=sys.argv[1]
    assert mode in ("standard","direct")
    chronology(mode)
    interposed(mode)
