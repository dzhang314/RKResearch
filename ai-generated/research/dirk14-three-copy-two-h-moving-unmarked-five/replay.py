"""Moving five rows, two exterior H labels, fourth dual direction at a fresh v."""
import sympy as S
t,r,Y,p=S.symbols("t r Y p")
R=S.Rational
Q=S.Poly(5*t*t-14*t+5,t,domain=S.QQ)
assert Q.is_irreducible
F=S.QQ.frac_field(r,Y,p)
Q=Q.set_domain(F)


def red(z):
    n,d=S.fraction(S.cancel(z))
    a=S.Poly(n,t,domain=F).rem(Q)
    b=S.Poly(d,t,domain=F).rem(Q)
    return S.factor((a*b.invert(Q)).rem(Q).as_expr())


def eq(a,b):
    c=red(a-b)
    assert c==0, c


def dot(a,b):
    assert len(a)==len(b)
    return red(sum(S.sympify(x)*y for x,y in zip(a,b)))


def J(f,z):
    return red(sum(a*z**(k[0]+1)/(k[0]+1) for k,a in S.Poly(f,Y).terms()))


def card(s,i):
    return S.prod((Y-x)/red(s[i]-x) for j,x in enumerate(s) if j!=i)


def fit(s,b):
    assert len(s)==len(b)
    return [dot([S.Poly(card(s,i),Y).nth(j) for j in range(len(s))],b)
            for i in range(len(s))]


def vm(A,v):
    return S.Matrix([red(x) for x in A*S.Matrix(v)])


def interp(s,b):
    return dot([card(s,i) for i in range(len(s))],b)


B=[(R(21,50),R(43,100)),(R(237,100),R(239,100))]
assert all(Q.eval(a)*Q.eval(b)<0 for a,b in B)
z=t*r
v=5*(r+z)/6
sites=[S.Integer(0),S.Integer(1),r,z,v]
for a in (t,t-1,t-2,2*t-1,5*t-1,t-5,1+t,31*t-20):
    assert red(a)!=0
for i,xi in enumerate(sites):
    for xj in sites[i+1:]:
        assert red(xi-xj)!=0
# The only variable guards are r and the three proper differences from 1.
# All other differences are a nonzero quadratic-field constant times r.

w=S.ones(5,1)
g=S.Matrix([0,R(1,6),0,0,0])
hr=red(r**3/(36*(r-1)))
hz=red(z**3*(2*r-z)/(36*(1-r)*(r-2*z)))
h=S.Matrix([0,0,hr,hz,0])
l3=red(3*(r-1)*(r-2))
R0=[0]*5
R1=[R(1,2),R(1,2),0,0,0]
R2=fit(sites[:3],[r,r*r/2,r**3/3])+[0,0]
R3=fit(sites[:4],[z,z*z/2,z**3/3,z**4/4+l3*hz])+[0]
eq(R2[1],6*hr)
eq(R3[1],6*hz)
R4=[J(card(sites,i),v) for i in range(5)]
eq(R4[1],0)
eq(dot(R4,list(h)),0)
A=S.Matrix([R0,R1,R2,R3,R4])
assert A.is_lower
C=[S.Matrix([red(x**j) for x in sites]) for j in range(7)]
D=[vm(A,C[j])-C[j+1]/(j+1) for j in range(6)]
G=D[2]
H=vm(A,G)-G/2
U=vm(A,S.diag(*sites)*H)
for i in range(5):
    eq(G[i],g[i])
    eq(H[i],h[i])
    eq(vm(A,S.diag(*sites)*G)[i],g[i]/2+h[i])
assert red(U[4])!=0
eq(U[4],(r-z)*R4[2]*hr)
eq(U[4],-r**5*(31*t-20)/(972*(r-1)))
bound=S.Matrix.hstack(G,H,S.diag(*sites)*H,U)[1:5,:]
eq(bound.det(),G[1]*hr*hz*(z-r)*U[4])
assert red(bound.det())!=0

ell={0:S.Integer(0),1:S.Integer(0),2:S.Integer(0),3:l3}
k=[0,0,1,R(3,2),R(9,5),S.Integer(2)]
ell[4]=interp([r,z],[red(D[4][i]/h[i]) for i in (2,3)])
eta=red(D[5][4]/U[4])
assert red(eta)!=0
eq(eta,4*r*(r-1)*(2*t-1))
ell[5]=interp([r,z],[red((D[5][i]-eta*U[i])/h[i]) for i in (2,3)])
for j in range(6):
    for i,xx in enumerate(sites):
        eq(D[j][i],k[j]*G[i]+H[i]*ell[j].subs(Y,xx)+(eta*U[i] if j==5 else 0))
AH=vm(A,H)
m0=interp([r,z],[red(AH[i]/h[i]) for i in (2,3)])
for i,xx in enumerate(sites):
    eq(AH[i],H[i]*m0.subs(Y,xx))
print("Both moving real embeddings: five literal lower rows, original scalar D0...D5 and G/H/U marked actions paid.")
print("The fifth receiver has zero G and H, zero actual AH, and strictly nonzero U, giving four independent dual columns.")
print("The original sixth-degree primitive coefficient of U is nonzero.")

# Generic original fifth equations before specializing the actual moving fixture.
rr,zz,vv=S.symbols("rr zz vv")
Cq=3*vv**2-5*(rr+zz)*vv+10*rr*zz
M=(rr**2*(rr-2*zz)*(zz-vv)*(vv-2*zz)
   +zz**2*(2*rr-zz)*(rr-vv)*(vv-2*rr))
Kq=5*rr**2-14*rr*zz+5*zz**2
assert S.factor(S.resultant(Cq,M,vv)-4*rr**2*zz**2*(rr-zz)**2*Kq**2)==0
assert S.factor(S.discriminant(Cq,vv)-5*Kq)==0
assert S.cancel(S.rem(M,Cq,vv)+(zz-rr)*Kq*(2*rr*zz-(rr+zz)*vv)/3)==0
eq(Cq.subs({rr:r,zz:z,vv:v}),0)
eq(M.subs({rr:r,zz:z,vv:v}),0)
print("The original fifth AG and AH compatibility reduces exactly to the quadratic exterior-ratio factor and the double calibrated receiver.")
