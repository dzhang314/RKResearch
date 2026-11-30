"""Exact arithmetic for the two actual physical-13 branches."""
import sympy as S
R = S.Rational
a,l,n,z,s = S.symbols("a lam n z s")
U0,U1,U2 = S.symbols("u0 u1 u2")
G = (U0*(n+2-l)*(n+3-l) + a*U1*(n+1)*(n+3-l)
     + a**2*U2*(n+1)*(n+2) - a*(n+3-l))
assert S.factor(G.subs(n,l-3)) == U2*a**2*(l-2)*(l-1)
assert S.cancel(G.subs({U0:a/(1-l),U1:-1/(1-l),U2:0})) == 0
assert a-a/2 == a/2
# lambda=2, a nonzero: the two low equations and the forced fifth read.
U = [-a+a**2*U2,1-2*a*U2,U2]
B = [0]+[j*a**(j-1) for j in range(1,6)]
assert all(S.expand(sum(U[j]*B[n+j] for j in range(3))
                    - B[n+1]/(n+1))==0 for n in range(4))
assert S.expand(sum(u*s**j for j,u in enumerate(U)) - (a-s)*(U2*a-U2*s-1)) == 0
assert R(1)-2*R(1,2)+R(1,3) == R(1,3)
# lambda=2 and a=0: only the first marked B moment survives through four.
q,m,h = S.symbols("y1 y2 B1")
B = [0,h,0,0,0]
assert [B[j+2]-(q+m)*B[j+1]+q*m*B[j] for j in (1,2)] == [q*m*h,0]
# Literal silent physical 13, after the two nonzero scalings.
C = [-R(1,2),-R(1,6),-R(1,12),-R(1,20),z]
V = S.Matrix([C[:3],C[1:4],[1,s,s**2]])
delta = 10*s**2-8*s+1
rhs = S.Matrix([-R(1,6),-R(1,24),0])
assert S.expand(V.det()-delta/720) == 0
assert S.expand(V[:,0:2].row_join(rhs).det()-(s-1)/144) == 0
num = S.Matrix([s*(10*s-7),7-10*s**2,10*(s-1)])
assert all(S.expand(e)==0 for e in V*num-2*delta*rhs)
assert S.expand(60*(sum(num[j]*C[j+2] for j in range(3))
                    -2*delta*C[3]/3)-(s-1)*(600*z+19)) == 0
D = [S.expand(S.sympify(C[j+1]).subs(z,-R(19,600))-s*C[j]) for j in range(4)]
G = S.Matrix([[D[j+1],-D[j],D[j+1]/(j+1)] for j in range(3)])
assert S.expand(G.det()-delta/648000) == 0
print("regular and singular active lifts checked; literal silent determinants Delta/720, (s-1)/144, Delta/648000")
