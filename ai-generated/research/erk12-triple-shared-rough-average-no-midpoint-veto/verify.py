"""Original old chronology and the primitive-rank loss, exactly over Q."""
import sympy as S
Y,a,b,p,r,t,x,nu,dp,v=S.symbols('Y a b p r t x nu dp v')
Q=S.Rational
I=lambda u,z:S.integrate(u,(Y,0,z))
eq=lambda f,g=0:S.cancel(f-g)==0

# Actual first nonzero row and actual b<-a coefficient x.
da=-a*a/2; db=x*a-b*b/2
sing=b*(b-a)/(2*a)
assert eq(a*db-b*da,a*a*(x-sing))
assert eq(db.subs(x,sing),-a*b/2)
jb=S.cancel(sing*da/db.subs(x,sing))
J=S.cancel(jb*(Y-a)/(b-a))
assert eq(J,(Y-a)/2)
# At earlier labels d=-a*c/2, and J(1)d_R is the actual next Ld.
branch=S.solve(-a*(dp+Q(1,2))/2-J.subs(Y,1)*dp,dp)
assert branch==[-a/2]
assert (-a/2)*Q(1,2)!=0
# x=0 gives E=2Y/3 and J=0. At raw R, Ld=-Lc²/2=0
# and actual cubic relation Lc²=(2/3)Lc, so d_R=-1/2.
assert eq(-a**3/3,(2*a/3)*da) and eq(-b**3/3,(2*b/3)*db.subs(x,0))
assert S.solve(S.Matrix([v-Q(2,3)*(dp+Q(1,2)),-v/2]),(v,dp))=={v:0,dp:-Q(1,2)}
# Original supported beta identity: its c² test is its actual cubic defect.
assert eq(v/3-(Q(1,3)-v),Q(4,3)*(v-Q(1,4)))
print('actual prefix [1,c,d] singularity and zero b<-a tap contradict paid cubic; M_p(Cd)=0 forces M_p(c³)=0')

# Rank two on the two leading-clock primitive tests for all real nonzero p,r.
f=Y*(Y-p)*(Y-r)
det=S.Matrix([[I(f,p),I(Y*f,p)],[I(f,r),I(Y*f,r)]]).det()
assert eq(det,-p**3*r**3*(r-p)**3/120)
# Rank drop in rank-one old family: primitive roots 0 (double), p,r,t.
F=Y**2*(Y-p)*(Y-r)*(Y-t)
v0=S.diff(F,Y)
assert eq(v0.subs(Y,r)-nu*v0.subs(Y,p),(r-p)*(r*r*(r-t)+nu*p*p*(p-t)))
assert eq((v0.subs(Y,r)-nu*v0.subs(Y,p)).subs(t,(r**3+nu*p**3)/(r*r+nu*p*p)))
print('true I_p,I_r always independent; rank-one third rank loss satisfies (r²+nu*p²)t=r³+nu*p³')
K=Y*(Y-1)*(2*Y-1)
assert eq(I(K,Y),Y**2*(Y-1)**2/2)
assert I(K,Q(1,2))==Q(1,32)
assert eq(I(K*((2*Y-1)**2-Q(1,3)),Y),Y**2*(Y-1)**2*(2*Y-1)**2/3)
print('exact continuous Gram midpoint and genuinely nonzero last-live primitive')
