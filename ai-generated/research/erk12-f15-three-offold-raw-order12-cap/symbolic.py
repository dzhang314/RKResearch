"""Uncancelled moment identities in the all-off-old raw chart."""
from sympy import Matrix, Rational as Q, factor, simplify, symbols
def eq(a,b=0):
    assert factor(a-b)==0,(a,b,factor(a-b))

w,g,z,SZ,SW,x,b=symbols("w g z Sz Sw xi beta")
U=symbols("U0:6");D=symbols("D0:6")
for j in (2,3):
    # (X-z)P= Pstar, using the two original P primitive moments.
    orig=SZ*(j*x*U[j-1]+j*b*D[j-1])-(j+1)*(x*U[j]+b*D[j])-U[j]-(w-g)*D[j]
    target=(g-z-(j+1)*b)*D[j]+j*SZ*b*D[j-1]
    defect=SZ*(j*x*U[j-1]-D[j])+SW*D[j]-(1+(j+1)*x)*U[j]
    eq((orig-target-defect).subs({SZ:1-z,SW:1-w}))
print("uncancelled j=2,3 original P/Pstar compatibility")
eq(b*SZ*((1+3*x)/(SW*x)-(1+2*x)/(SW*x))-b,b*(SZ/SW-1))
print("regular difference fans only through the literal z-to-w tap")

ep=symbols("epsilon")
vN,k,U4,U5,dx,C4,C8,J,Qm=symbols("vN k U4 U5 dx C4 C8 J Qm")
# Qm is the true degree-five mark of the mixed original input.
d4=vN-U5/5
VL=vN-k/9-(g-w)*dx*C8*U4
scalarL=J-k/9-(g-w)*dx*C4
eq(-d4+VL-scalarL+J-Qm/5,
   (U5-Qm)/5+(g-w)*dx*(C4-C8*U4))
eq(-ep/4-ep/9,-13*ep/36)
print("original third degree-twelve error and all mixed fourth cancellations")

E,Z,W=symbols("E Z W", nonzero=True)
r=symbols("r0:7")
M=[E*r[j]-r[j+1] for j in range(6)]
def pe(j):
    return Z*W*r[j]-(Z+W)*r[j+1]+r[j+2]
def pz(j):
    return W*M[j]-M[j+1]
s0={r[2]:0,r[3]:0,r[4]:0,r[5]:0,r[6]:U[4]}
s4={r[1]:0,r[2]:0,r[3]:0,r[4]:0,r[5]:U[3]}
for sub,lo,hi in ((s0,2,4),(s4,1,3)):
    for j in range(lo,hi+1):
        want=U[hi] if j==hi else 0
        eq(pe(j).subs(sub),want)
        eq(pz(j).subs(sub),want)
eq((E*r[2]/3)*(E**3*r[2]/5)-(E**2*r[2]/4)**2,E**4*r[2]**2/240)
eq((r[2]/2)*(E**2*r[2]/4)-(E*r[2]/3)**2,E**2*r[2]**2/72)
print("zero-Xi and minus-one-fourth: exact nongeometric rows and compensated tails")

# Scalar dark recurrence after the literal zero-tap interchange.
zz,e,r0=symbols("zeta e r0")
rr=[r0]
for j in range(3):
    rr.append(simplify((sum(rr[:j+1])+(j+1)*(j+2)*zz*e*rr[j])/((j+1)*(1+(j+2)*zz))))
pp=[rr[j+1]-e*rr[j] for j in range(3)]
eq(pp[0]*pp[2]-pp[1]**2,
   2*r0**2*zz**2*(e-1)**4*(zz+1)/((2*zz+1)**2*(3*zz+1)**2*(4*zz+1)))
print("separately regenerated dark scalar recurrence determinant")
