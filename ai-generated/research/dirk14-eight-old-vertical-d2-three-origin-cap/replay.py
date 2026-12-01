"""Degree-four origin ingress into the exact Q(sqrt(6)) two-pure contact."""
from pathlib import Path
from runpy import run_path
import sys
from sympy import cancel, fraction, gcd, invert, rem, symbols

base=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(base/"dirk14-eight-old-diffuse-d2-origin-return-prefix"))
from causal import defect, ev, head, primitive, r, read_mark, t, x, zero

D=r*r-4*r+1
E=5*r*r-14*r+5
U=r*r-3*r+1
z=-r*(r+1)/D
xs,hs,rows,T,R=head()
C=t*(t-1)*(t-r)
l,n=defect(T,(t-x)*C,x),primitive((t-x)*C,x)
m0,m1,m2=read_mark(T,xs[:3],hs[:3],1,x)
m1-=ev(R[1],x)
assert m0*l*l-m1*n*l+m2*n*n==x**5*(r-x)*(x-1)*(D*x+r*(r+1))**2/(200*(r-2)**2*(2*r-1))
lz=defect(T,(t-z)*C,z)
nz=primitive((t-z)*C,z)
hz=-r*r*(r-2)*(r+1)*E/(6*D**3)
assert lz==3*r*r*(r+1)**2*U/(10*(r-2)*D**2) and nz+lz*hz==zero
rr=symbols("r")
pu=U.numer.as_expr()


def red(q,p):
    n0,d0=fraction(cancel(q.as_expr()))
    return rem(rem(n0,p,rr)*invert(d0,p,rr),p,rr)


m0,m1,m2=read_mark(T,xs[:3],hs[:3],1,z)
m1-=ev(R[1],z)
assert red(m2,pu)==1-3*rr/2
assert red(m1+2*m2*hz,pu)==red(m0-m2*hz*hz,pu)==0
assert gcd(pu,2-3*rr)*gcd(pu,2*rr-3)==1
pe=E.numer.as_expr()
assert red(z-5*(r+1)/6,pe)==0
assert 6*r*hs[2]==r**3*(2-r)/(2*r-1)
print("True degree-four scalar and first multiplied mark only: pure third has the exact two-support embedding and clock.")
run_path(str(base/"dirk14-eight-old-one-local-axis-small-support-cap"/"replay.py"),run_name="__main__")
