"""Exact polynomial arithmetic for the last-donor collision."""
import sympy as S

k,v,u=S.symbols('k v u')
g=S.symbols('g0:4')
q=S.Rational
gj=[g[0],
    (k*v+q(1,2))*g[0]/(k+q(1,2))]
gj.append(((k*v+q(1,6))*gj[1]+gj[0]/6)/(k+q(1,3)))
gj.append(((k*v+q(1,12))*gj[2]+(gj[0]+gj[1])/12)/(k+q(1,4)))
f=lambda a:S.factor(S.cancel(a))

def moments(gj):
    m=[b-v*a for a,b in zip(gj[:-1],gj[1:])]
    R0=(m[0]-m[1])/2
    R1=(m[0]+m[1]-2*m[2])/6
    D=R1*m[0]-R0*m[1]
    Dv=R1*(m[1]-v*m[0])-R0*(m[2]-v*m[1])
    return [*m,R0,R1,D,Dv]

m0,m1,m2,R0,R1,D,Dv=moments(gj)
assert f(Dv)==0
assert not f(D-2*g[0]**2*k**3*(v-1)**4/((2*k+1)**2*(3*k+1)**2*(4*k+1)))
assert not f(m1-v*m0-R0*(k+1)/k)
assert not f(R0-g[0]*k*(v-1)**2/((2*k+1)*(3*k+1)))
for j0,K,den in [(1,q(-1,2),g[1]**2*(v-1)**2),(2,q(-1,3),g[2]**2/2),(3,q(-1,4),0)]:
    E=[(K+q(1,j+2))*g[j+1]-K*v*g[j]-sum(g[:j+1])/((j+1)*(j+2))for j in range(3)]
    z=S.solve(E,[a for i,a in enumerate(g)if i!=j0])
    assert all(z[g[i]]==0 for i in range(j0))
    m0,m1,m2,R0,R1,D,Dv=moments([w.subs(z)for w in g])
    assert not f(Dv)
    assert not f(D-den)
    if j0==3:assert (m0,m1,m2)==(0,0,g[3])
a,b,X=S.symbols('A B X')
rho=[a*u**j+b for j in range(5)]
assert S.Matrix(3,3,lambda i,j:rho[i+j]).det().expand()==0
p0,p1=S.symbols('p0 p1')
L=(X-u)*(p0+p1*X)
T=[(1-X)/2,(1-X)*(1+2*X)/6]
E=lambda z:a*z.subs(X,u)+b*z.subs(X,1)
assert not f(E(X*L)-E(L))
assert not f(E(T[0])-E(T[1])-a*(u-1)**2/3)
print('Regular collision determinant and all three singular κ payoffs checked exactly.')
