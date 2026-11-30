"""Exact regular five-site obstruction without a second-row diagonal."""
import sympy as S
from sympy.polys.fields import field
from sympy.polys.rings import ring

K,u,v,l=field("u,v,l",S.QQ)
R,x=ring("X",K)


def J(f):
    return R.from_dict({(i+1,):z/(i+1) for (i,),z in f.items()})


def invert(f,m):
    a,b=m,f
    s,t=R.zero,R.one
    while b:
        q,r=divmod(a,b)
        a,b=b,r
        s,t=t,s-q*t
    assert a.degree()==0
    s=s/a[(0,)]
    assert (f*s)%m==R.one
    return s


H=x*x+u*x+v
V0=1+l*x
b=K(1)/3-l
M=(J(H)-H*V0)/b
assert M.monic()==M and M.degree()==3
W=-J(J(H))
U=(W*invert(H,M))%M
B1,a=divmod(W-H*U,M)
assert not a
K8=u*u-8*v
K6=u*u-6*v
K16=3*u*u-16*v
E=2*l*u*v+K8
Q4=V0*B1-b*U
assert Q4==(3*l-1)*x*(K8*x-2*u*v)/(12*K16)
D=2*u*v/K8
eta=b/V0(D)
H3=H+eta*M
N=(x-D)*M
assert H3(D)==J(H)(D)/V0(D)
assert J(H)(D)==4*u*v*v*K6*K16/(3*K8**3)
iv=invert(H3,N)

# These are actual modular interpolation values from the four rows.
K1=(-J(J(M))*iv)%N
W1=W-eta*J(J(M))
Wb=(x-D)*W-2*J(W)
V=(Wb*iv)%N
U1=U+eta*K1
P=W1*V-Wb*U1
c=b*K8**3/(80*K6*K16*E)
assert P==c*x*x*(x-D)**2*N

R11=2*u*u-11*v
assert U1.get((0,),K.zero)==u*u*v*v*(4*l*R11-K8)/(10*K6*K16*E)
assert V.get((0,),K.zero)==-2*u*u*v*v*R11/(5*K8*K6*K16)
print("Exact general fourth linear factor, guarded fourth height, and nonzero fifth determinant coefficient.")
print("Two origin numerators: the first is proportional to 4*l*(2*u^2-11*v)-(u^2-8*v), the second to 2*u^2-11*v.")
