"""Exact arithmetic for the meanful real dense-five theorem."""
import sympy as S
x,z,y,h,u,e=S.symbols('x z y h u e')
Q=S.Rational
F=S.factor
def eq(a,b=0):
    assert F(a-b)==0,(a,b)
I=lambda f,j=h:S.integrate(f,(x,0,j))
M=S.Matrix([[z**(j+2)/(j+2) for j in range(3)],
    [Q(1,j+3)-z/(j+2) for j in range(3)],
    [Q(1,j+4)-z/(j+3) for j in range(3)]])
P=150*z**4-420*z**3+435*z*z-200*z+36
eq(M.det(),z*z*P/43200)
eq(P.subs(z,y+Q(7,10)),
   150*(y*y-Q(1,30))**2+4*(y-Q(13,40))**2+Q(619,1200))
print('Five dirties: exact nonzero marked moment determinant and real SOS')

# Normalize the first two clean nonzero labels to 1/2,1.
c=(e,Q(1,2),S.S(1));d=(-e*e/2,S.S(0),S.S(0))
r3=[1/(8*e)]
r4=[-1/(2*e),S.S(2)]
dot=lambda a,b:sum(k*t for k,t in zip(a,b))
vs=[dot(r,d) for r in (r3,r4)]
assert list(map(F,vs))==[-e/16,e/4]
lam=2/(3*e)-2
coef=lambda x:(1-x)/(2*e)-2*e
for r,v,j in [(r3,vs[0],1),(r4,vs[1],2)]:
    eq(dot(r,[t*t for t in c])-c[j]**3/3,lam*v)
    eq(dot(r,[t**3 for t in c])-c[j]**4/4,coef(c[j])*v)
M=S.Matrix([[1,Q(1,2),1],[Q(1,3),Q(1,4),1],
    [(1-u)/4,Q(1,8),1]])
eq(M.det(),(1-u)/16)
T=(M.inv()*S.Matrix([u*u/2,u**3/3,u**4/4]))[0]
eq(T,u*u*(1-u))
print('One label: exact literal stage-3/4 calibration and stage-6 T read')

N=x*(x-1)*(x-Q(1,2))*(x-h)
D=6*h*h-15*h+10
eq(D,6*(h-Q(5,4))**2+Q(5,8))
eq(I(N),-h**3*D/120)
eq(I(x*N),-h**4*(h-1)*(4*h-5)/120)
U=F(I(x*N)/I(N))
assert U.subs(h,1)==0 and U.subs(h,Q(1,2))==Q(3,16)
eq(I((x*(x-1)*(x-Q(1,2))*(x-U)).subs(h,Q(1,2)),Q(1,2)),Q(11,15360))
print('One label: ordinary degree-five mesh and both terminal collisions audited')

G=-I(x*(x-1)*(x-u)*(x-h))/4-u*(u-1)*I(N)
B=u*D-3*h*h+5*h
eq(G,h**3*(2*u-1)*B/240)
eq(B.subs(u,U),2*h*(2*h*h-6*h+5))
eq(2*h*h-6*h+5,2*(h-Q(3,2))**2+Q(1,2))
print('One label: true three marked v moments force the forbidden u=1/2')
