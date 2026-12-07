"""The complete one-head exit: new Cauchy linear hull and actual stage-eleven gate."""
from flint import nmod_poly, nmod_mat

# Reconstructed nonzero marker roots for the rational/branch exceptions,
# from the separately pinned exact characteristic-zero input certificates.
def marker_check(p,z,t,e_expected):
    z=z%p;t=t%p
    X=nmod_poly([0,1],p)
    D=lambda Y:132*Y**5-330*Y**4+300*Y**3-120*Y**2+20*Y-1
    P=(3*z*z-15*z+20)%p
    slope=(8*int(D(z*t))*pow(z*z*P,-1,p)-int(D(2*t)))*pow(z-2,-1,p)%p
    assert slope!=0
    e=(2-int(D(2*t))*pow(slope,-1,p))%p
    assert e==e_expected and e!=0 and int(t*e*D(t*e))%p!=0
# H284, z=3 field50, and z=5/3 field65 (z=5/3 has residue73).
marker_check(1009,220,629,153)
marker_check(997,3,103,679)
marker_check(107,73,53,79)

p=109
X=nmod_poly([0,1],p)
one=X*0+1
zero=X*0
i=lambda a:pow(int(a)%p,-1,p)
D5=lambda Y:132*Y**5-330*Y**4+300*Y**3-120*Y**2+20*Y-1
D=D5(X);F=X*D
z,r,t,x=30,10,61,99
P=(3*z*z-15*z+20)%p
assert len({(t*j)%p for j in (2,z,r,x)})==4
assert all(D5(t*j)%p != 0 for j in (2,z,r,x))
E4=one
for a in (2,z,r,x):
    E4*=X-t*a
# Exact terminal-removed Lobatto numerator, from scalar quadrature.
L=zero
for j,coef in enumerate(F.coeffs()):
    for k in range(j):
        L+=int(coef)*i(k+1)*X**(j-1-k)
term,rem=divmod(F-1,X-1)
assert not rem
L-=i(42)*term
assert L==nmod_poly([96,76,78,52,21,51],p)
assert (L*E4).gcd(D).degree()==0
cols=[L*E4*X**j%D for j in range(4)]+[X]
rhs=-(L*E4*X**4)%D
def c(q,j):return int(q[j]) if j<len(q) else 0
mat=nmod_mat([[c(q,j) for q in cols] for j in range(5)],p)
b=nmod_mat([[c(rhs,j)] for j in range(5)],p)
assert int(mat.det())==38
sol=mat.inv()*b
U4=X**4+sum((int(sol[j,0])*X**j for j in range(4)),zero)
nu=int(sol[4,0])
assert U4==nmod_poly([72,41,74,41,1],p) and nu==91
assert not (L*E4*U4+nu*X)%D
assert (E4*U4)[0]!=0
print('q=1 Cauchy hull: unit matrix det 38; quartic [72,41,74,41,1], nu=91 modulo 109; origin inactive.')

# Rebuild the true early charge from its actual calibrated formula.
Ls=int(D5(2*t))%p
lam=(8*int(D5(z*t))*i(z*z*P)-Ls)*i(z-2)%p
assert lam==14 and Ls==2*lam
W=-2*i(3*lam)*D5(t*X)
J=lambda q:nmod_poly([0]+[int(v)*i(k+1) for k,v in enumerate(q.coeffs())],p)
Kr=X*(X-2)*(X-z)
Er=(X-1)*Kr;E=(X-r)*Er
Br=J(Er);B1=J(X*Er)
S5=-(X*(z-2)**2+z*z-7*z+12)*i(P)
Dfit=S5+(3+z+r)*i(5)
Bs=B1+(5*S5+3+z)*Br
M=W-5*Br
mr,mx=int(M(r)),int(M(x))
assert [mr,int(E(x)),int(Dfit(r)),int(Dfit(x))]==[35,101,13,54]
Cs=int(Kr(r))**2*i(2*mr)%p
V=(r+r*(r-1)*(2*z+1-3*r-5*Cs))%p
assert V!=0
tau=V*(r-2)*(r-z)*i(mr)%p
Ps=-Kr*Kr.derivative()-5*Cs*Er
delta=(int(Ps(x))-tau*(mx-5*int(E(x))))*i(int(E(x)))%p
psi=Cs-(X-r)*tau-delta*Dfit
J11,rem=divmod(psi*M-Kr*Kr*i(2)-delta*Bs,(X-2)*(X-z)*(X-r)*(X-x))
assert not rem and J11==nmod_poly([40,91,46],p)
assert U4.compose(t*X).gcd(J11)==one
print('Original stage-11 charge leader 46 unit and quotient [40,91,46]; gcd with U4(61X)=1 modulo 109.')
print('Together with the pinned neutral and nonneutral ingress exclusions, every stated q=1 late-surplus chart is impossible.')
