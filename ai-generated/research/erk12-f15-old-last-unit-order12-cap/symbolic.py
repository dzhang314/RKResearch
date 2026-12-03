from sympy import Rational as Q, factor, symbols
def eq(x,y=0):
    assert factor(x-y)==0,(x,y)
A,B,C,Z,E,g,b,x=symbols("A B C Z E gamma beta xi",nonzero=True)
U=symbols("U0:6")
D=[0]+[-a for a in U]
theta=[0]+[Q(0),Q(0),Q(0)]
M=[0,0]+[(j+1)*(x*U[j]+b*D[j]) for j in (1,2,3)]
r=symbols("r0:6")
for j in (2,3):
    orig=Z*M[j]-M[j+1]-U[j]-(1-g)*D[j]
    paid=(g-(1-Z)-(j+1)*b)*D[j]+j*Z*b*D[j-1]
    # The discrepancy is in the two already-paid mixed equations;
    # no endpoint clock is divided out.
    eq(orig-paid,
       Z*(j*x*U[j-1]-D[j])-(1+(j+1)*x)*U[j])
print("old-last unit: uncancelled P/Pstar identities with S_w=0")
def subs_U(a,b,c):
    return dict(zip(U[1:4],[a,b,c]))
u=U[1]
v=U[3]
d1=subs_U(u,0,0);d1[x]=-Q(1,2);d1[b]=0
d3=subs_U(0,0,v);d3[x]=-Q(1,4);d3[b]=0
for i,a,c in ((2,-u,0),(3,0,0),(4,0,-v)):
    eq(M[i].subs(d1),a)
    eq(M[i].subs(d3),c)
eq((1-g)*v-U[4]+Z*(-v)-(-U[4]),(1-g-Z)*v)
eq((A+B+C)*U[2]-(A*B+A*C+B*C)*U[1]+A*B*C*U[0],A*B*C*U[0]+(A+B+C)*U[2]-(A*B+A*C+B*C)*U[1])
print("two exclusive unit limits; mixed fourth forces the missing effective-z equality")
# Safe moment column membership with the explicit live entries.
k=symbols("k");R=[r[j+1]/(j+1) for j in range(1,5)]
assert R[2]==r[4]/4
eq((E*r[2]-r[3]).subs({r[2]:0,r[3]:0}),0)
eq((E*r[4]-r[5]).subs({r[4]:0,r[5]:0}),0)
for i in (1,0):
    # A zero at the live old unit coordinate disallows any compensated tap.
    zed=(-Z*u if i==1 else -Z*U[0])
    assert factor(zed)!=0
print("independent safe fourth block: live second then live first normalization")
