"""Exact original four-raw signed-adjoint and interpolation identities."""
import sympy as S

x, a, s, l0, l1, ls, le = S.symbols("X a s l0 l1 ls le")
b = (1 + 2*a)/3
c = S.Matrix([[a, b, s, 1]])
T = c.applyfunc(lambda u: 1-u)
L = S.Matrix([[l0, l1, ls, le]])
M = S.zeros(4)
M[1, 0] = T[0]**2/(2*T[1])
M[2, 1] = T[1]**2/(2*T[2])
for i in range(3):
    M[3, i] = T[i]-sum(M[j, i] for j in range(3))
B = S.diag(1/l0, 1/l1, 1/ls, 1/le)*M*S.diag(l0, l1, ls, le)
def phi(j):
    return T.applyfunc(lambda u: u**j)
def df(j):
    return L.multiply_elementwise(phi(j))*B - L.multiply_elementwise(phi(j+1))/(j+1)
def cz(f):
    assert S.cancel(f) == 0
for v in df(0):
    cz(v)
for v,w in zip(df(1),(0,0,-ls*T[2]**2/2,0),strict=True):
    cz(v-w)
for i in (0, 3):
    cz(df(2)[i])
cz(df(3)[0]+l0*T[0]**4/36)
cz(df(3)[3])
P = (x-a)*(x-b)*(x-1)
bases = [S.prod((x-v)/(u-v) for v in (a,b,1) if v!=u) for u in (a,b,1)]
for i in range(3):
    cz(x**i - sum(u**i*p for u,p in zip((a,b,1),bases,strict=True)))
cz((1-x)**3-sum((1-u)**3*p for u,p in zip((a,b,1),bases,strict=True))+P)
cz(bases[1]-(1-x)*(x-a)/(T[1]*(b-a)))
cz(S.cancel(B[1,0]*T[1]*(b-a)/(l0*T[0]/l1)) - T[0]**2/6)
cz(df(3)[0]/(B[1,0]*l1*T[1]*(b-a)) + T[0]/6)
cz(b+T[0]/6-(1+a)/2)
print("actual second/third/fourth adjoints, weighted b amplitude, signed midpoint correction")

u,v,w,y=S.symbols("u v w y")
old=S.prod(x-j for j in range(9))
p8=u*x**8+v*x**7
cz(S.rem(x*p8,old,x)-x*p8+u*old)
old5=S.prod(x-j for j in range(5))
D=old5*(w*x*x+v*x+u)
J=S.rem(D+y*x**4,old5,x)
assert S.degree(J,x)<=4 and S.Poly((D+y*x**4-J)/old5,x).nth(2)==w
f0,f1,h,k,k5h,ce=S.symbols("f0 f1 h k K5h Ce")
cz((f1-k*k5h*h*ce)-h*(f0-k*k5h*ce)-(f1-h*f0))
for n in (4,5):
    q=S.Poly(S.jacobi(n,1,1,2*x-1),x).monic().as_expr()
    for j in range(4):
        cz(S.integrate(x*(1-x)*x**j*q,(x,0,1)))
print("actual marked K9 remainder and grade-seven K5 P2 quotient; both real Jacobi directions")
