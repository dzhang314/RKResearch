"""Two-anchor original fourth determinant, including a genuine zero scalar debt."""
import sympy as S
Q=S.Rational
eq=lambda f,g=0:S.cancel(f-g)==0
k,u,e,z0,z1=S.symbols("k u e z0 z1")

def top(D,f,g,claim):
    phi=[S.Integer(0)]+[S.factor(D[j+1]-D[j]) for j in range(1,5)]+[z0,z1]
    for h in (f,g):
        assert eq(sum(D[j]*h[j] for j in range(1,5)))
        assert eq(sum(phi[j]*h[j] for j in range(1,5)))
    def part(h):
        a=S.factor(sum(h[j]*phi[j+1]/(j+1) for j in range(1,5)))
        b=S.factor(sum(h[j]*phi[j+2]/(j+1) for j in range(1,5))-e*a)
        return a*u+b
    I=lambda h:sum(h[j]*u**(j+1)/(j+1) for j in range(1,5))
    M=S.Poly(I(g)*part(f)-I(f)*part(g),u)
    assert M.degree()==6 and eq(M.nth(6),claim) and claim!=0
    assert eq(M.nth(5),-(e+2)*M.nth(6))

D=[S.Integer(0),S.Integer(1)]
for j in range(1,5):
    D.append(S.factor(-(j+1)*k*D[-1]/(1-(j+1)*k)))
phi=[S.Integer(0)]+[S.factor(D[j+1]-D[j]) for j in range(1,5)]
B=S.Matrix([[D[1],D[2]],[phi[1],phi[2]]])
assert eq(B.det(),-2*k*k/((2*k-1)**2*(3*k-1)))
f1,f2=(B.inv()*S.Matrix([-D[3],-phi[3]])).applyfunc(S.factor)
g1,g2=(B.inv()*S.Matrix([-D[4],-phi[4]])).applyfunc(S.factor)
top(D,[0,f1,f2,1,0],[0,g1,g2,0,1],
    12*k**5/(5*(2*k-1)*(3*k-1)**2*(4*k-1)**2*(5*k-1)))
for kk,D,f,g,cc in [
    (Q(1,2),[0,0,1,3,6,10],[0,3,-3,1,0],[0,8,-6,0,1],Q(1,5)),
    (Q(1,3),[0,0,0,1,4,10],[0,1,0,0,0],[0,0,6,-4,1],Q(1,10))]:
    assert all(eq((1-(j+1)*kk)*D[j+1]+(j+1)*kk*D[j]) for j in range(1,5))
    top(D,f,g,cc)
print("live z_s: nonzero exact degree-six determinant, including kappa=1/2,1/3, and fourth collision at s")

Y,p,t=S.symbols("Y p t")
grid=(p,t,S.Integer(1))
for j0 in (1,2):
    z=S.Matrix([[x**j for x in grid] for j in range(j0,j0+3)]).det()
    assert eq(z,S.prod(x**j0 for x in grid)*S.prod(y-x for i,x in enumerate(grid) for y in grid[i+1:]))
print("kappa=0,1/4,1/5 cannot pay the actual three-node Vandermondes")

# z_s=0: s=1 and the two literal zero primitive reads on B,YB.
I=lambda f,x:sum(a*x**(int(i[0])+1)/(int(i[0])+1) for i,a in S.Poly(f,Y).terms())
b=Y*(Y-p)*(Y-t)
assert eq(12*I(b,1),3-4*(p+t)+6*p*t)
assert eq(60*I(Y*b,1),12-15*(p+t)+20*p*t)
E,F=S.symbols("E F")
m=S.solve((3-4*E+6*F,12-15*E+20*F),(E,F))
assert m=={E:Q(6,5),F:Q(3,10)}
P=10*p*p-12*p+3
def red(z):
    a,b=S.fraction(S.cancel(z.subs(t,Q(6,5)-p)))
    return S.rem(a*S.invert(b,P,p),P,p).expand()
v=S.Matrix([[p,t],[p*p,t*t]]).inv()*S.Matrix([Q(1,2),Q(1,3)])
mp,mt=[red(w) for w in v]
assert red(mp-11*Q(1,18)+5*p/18)==0 and red(mt-5*(p+1)/18)==0
S.invert(mt,P,p)
nu=red(-mp/mt)
assert nu==32*p/25-Q(227,125)
S.invert(nu,P,p)
for j in range(1,5):
    assert red(I(Y**j,1)-mp*p**j-mt*t**j)==0
f=Y**3-3*Y**2/2+Y/2
g=Y**4-9*Y**2/5+4*Y/5
for h in (f,g):
    assert h.subs(Y,1)==I(h,1)==0
    assert red(h.subs(Y,t)-nu*h.subs(Y,p))==0
L=lambda f:((t-u)*I(f,p)+(u-p)*I(f,t)/nu)/(t-p)
ans=u*u*(u-1)**2*(16*p-9)*(10*u*u-12*u+3)/5000
assert red(I(g,u)*L(f)-I(f,u)*L(g)-ans)==0
S.invert(16*p-9,P,p)
assert red(P)==0
assert red(10*(u-p)*(u-t)-(10*u*u-12*u+3))==0
print("zero z_s: original two primitive zero reads, live degree-two quotient, and only fourth-clock collisions")
