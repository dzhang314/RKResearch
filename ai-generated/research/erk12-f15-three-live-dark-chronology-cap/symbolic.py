"""Rational polynomial receipts for every chronological moment branch."""
from sympy import Matrix, Rational as Q, S, diff, expand, factor, integrate, symbols

x,e,z,w,h,l,a,xi,tau = symbols("x e z w h l a xi tau")
r=symbols("r0:5")
p=symbols("p0:4")
n=symbols("n0:3")

def eq(x,y=0):
    assert factor(x-y)==0,(x,y)

def primitive(P):
    return integrate(P,x)-integrate(P,x).subs(x,0)

def F(v,j):
    return (sum(v[:j+1])-(j+1)*v[j+1])/S((j+1)*(j+2))

def coll(v,L,j):
    return sum(v[:j+1])+(j+1)*(j+2)*L*e*v[j]-(j+1)*(1+(j+2)*L)*v[j+1]

# Fubini through the two grades actually used by the commutator, plus the third.
for j in range(3):
    g=(sum(x**i for i in range(j+1))-(j+1)*x**(j+1))/S((j+1)*(j+2))
    eq(diff((1-x)*g,x),-(1-x)*x**j)
    eq(((1-x)*g).subs(x,1))
f=symbols("f0:9")
P=sum(f[j]*x**j for j in range(9))
eq(primitive((x-e)*P),(x-e)*primitive(P)-primitive(primitive(P)))
for j in range(2):
    # Apply the exact Fubini write to U(IR)=l U(P) before using z.
    fm=[l*t for t in p]
    eq(fm[j+1]-e*fm[j]-F(fm,j),l*(p[j+1]-e*p[j])-l*F(p,j))
print("literal integral commutator: reflected degrees 0,1 and three exact Fubini polynomials")

rr=[r[0]]
for j in range(3):
    rr.append(factor((sum(rr)+(j+1)*(j+2)*l*e*rr[-1])/((j+1)*(1+(j+2)*l))))
    eq(coll(rr,l,j))
pp=[rr[j+1]-e*rr[j] for j in range(3)]
eq(pp[0]*pp[2]-pp[1]**2,2*r[0]**2*l**2*(e-1)**4*(l+1)/
   ((2*l+1)**2*(3*l+1)**2*(4*l+1)))
print("regular Hankel determinant: 2*r0^2*l^2*(e-1)^4*(l+1)/((2*l+1)^2*(3*l+1)^2*(4*l+1))")

cases=[
    (Q(-1,2),[0,r[1],(3*e-1)*r[1],3*e*(2*e-1)*r[1]],-(e-1)**2*r[1]**2),
    (Q(-1,3),[0,0,r[2],(4*e-1)*r[2]],-r[2]**2),
    (Q(-1,4),[0,0,0,r[3]],0),
]
eq(coll(r,Q(-1,2),0),(1-e)*r[0])
y1=(3-2*e)*r[0]
eq(coll([r[0],y1,r[2],r[3]],Q(-1,3),1),4*(e-1)**2*r[0])
y1=(2-e)*r[0];y2=(3*e**2-8*e+6)*r[0]
eq(coll([r[0],y1,y2,r[3]],Q(-1,4),2),-9*(e-1)**3*r[0])
for L,s,dd in cases:
    for j in range(3):
        eq(coll(s,L,j))
    pp=[s[j+1]-e*s[j] for j in range(3)]
    eq(pp[0]*pp[2]-pp[1]**2,dd)
print("three recurrence-pole fibres checked before division; Hankel minors -r1^2*(e-1)^2, -r2^2, 0")

eq(F([p[0],e*p[0],e**2*p[0]],1)-e*F([p[0],e*p[0]],0),
   (1-e)**2*p[0]/6)
for j in range(3):
    eq(coll([r[0]]*4,0,j))
eq(F([p[0],p[0],p[0],p[3]],2),(p[0]-p[3])/4)
R=(1-z)*p[0]
eq(tau*(R-a*R),tau*(1-a)*(1-z)*p[0])
print("l=-1 original first two common-z rows; l=0 paired first reflected moment")

pp=[S(0),S(0),r[3],p[3]]
eq(F(pp,1)+r[3]/3)
eq(12*(F(pp,2)+(p[3]-z*r[3])/3),p[3]-(4*z-1)*r[3])
nn=[S(0),r[3],(3*z-1)*r[3]]
eq(F(nn,0),-r[3]/2)
eq(F(nn,1),(S(1)/2-z)*r[3])
eq(-Q(1,2)*(nn[2]-a*nn[1])-F(nn,1),(a-z)*r[3]/2)
print("l=-1/4: true common-z third row and both reflected moments force a=z")

# No sign assumptions in the nonterminal physical Vandermonde.
c0,c1,c2,W0,W1,W2=symbols("c0 c1 c2 W0 W1 W2")
eq(Matrix([[f*c**j for c,f in [(c0,W0),(c1,W1),(c2,W2)]] for j in range(3)]).det(),
   W0*W1*W2*(c1-c0)*(c2-c0)*(c2-c1))
# Actual adjusted old cardinals (multiplied by their distinct-node derivatives).
eq((x-w)*(x-e)*P-(x-z)*(x-e)*P,(z-w)*(x-e)*P)
eq((x-z)*(x-w)*P-(x-z)*(x-e)*P,(e-w)*(x-z)*P)
print("signed physical Vandermonde and adjusted old e,z cardinals")
