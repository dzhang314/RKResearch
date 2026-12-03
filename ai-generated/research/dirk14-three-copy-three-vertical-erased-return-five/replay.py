import sympy as S

r,Y=S.symbols("r Y")
Q=S.Poly(5*r*r-14*r+5,r,domain=S.QQ)
assert Q.is_irreducible
brackets=[(S.Rational(2,5),S.Rational(43,100)),(S.Rational(237,100),S.Rational(12,5))]
assert all(Q.eval(a)*Q.eval(b)<0 for a,b in brackets)
assert all(a<b for a,b in brackets)
def red(F):
    n,d=S.fraction(S.cancel(F))
    a=S.Poly(n,r,domain=S.QQ).rem(Q)
    b=S.Poly(d,r,domain=S.QQ).rem(Q)
    assert b.gcd(Q).degree()==0
    return (a*b.invert(Q)).rem(Q).as_expr()
def polyred(P):
    return S.Add(*[red(a)*Y**k[0] for k,a in S.Poly(P,Y).terms()])
def eq(a,b):
    assert red(a-b)==0
def L(xs,i):
    y=xs[i]
    return polyred(S.prod((Y-z)/red(y-z) for j,z in enumerate(xs) if j!=i))
def interp(xs,ys):
    return polyred(sum(g*L(xs,i) for i,g in enumerate(ys)))
def J(f,z):
    return red(sum(a*z**(k[0]+1)/(k[0]+1) for k,a in S.Poly(f,Y).terms()))
def at(f,z):
    return red(f.subs(Y,z))
def Ap(A,q):
    return [red(a) for a in A*S.Matrix(q)]


u=5*(r+1)/6
xs=[S.Integer(0),S.Integer(1),r,u,u]
assert all(red(xs[i]-xs[j])!=0 for i in range(4)for j in range(i))
t=red(r**3*(r-2)*(u-1)/(6*(r-u)*(2*r-1)))
assert t!=0
ws=[1,1,1,0,1]
gs=[0,S.Rational(1,6),t,1,-1]
a=red((r**3/6-t)/(r-1)); b=red((r**3/3-r*r/2+t)/(r*(r-1)))
A=S.zeros(5,5)
A[1,0]=A[1,1]=S.Rational(1,2)
A[2,0],A[2,1],A[2,2]=red(r-a-b),a,b
m0=interp(xs[1:3],[S.Rational(1,2),red(a/(6*t)+b)])
A[3,0],A[3,1],A[3,2]=red(1/r),red(-1/(r-1)),red(1/(r*(r-1)))
A[3,3]=red(at(m0,u)-A[3,1]/6-A[3,2]*t)
B=[0,0,1,1+r]
sites=xs[:4]
# Scalar aggregate solution into 0,1,r and the actual live self.
for i,k in enumerate((0,1,2,4)):
    f=L(sites,i)
    A[4,k]=red(J(f,u)+gs[4]*sum(S.Poly(f,Y).nth(j)*B[j] for j in range(4)))
A[4,3]=red(gs[4]*at(m0,u)-sum(A[4,j]*gs[j] for j in (0,1,2,4)))
assert A.is_lower and ws[3]==0 and ws[4]!=0
F3=Y*(Y-1)*(Y-r);F4=(Y-u)*F3
eq(J(F4,u),0)
eq(A[4,4],J(F3,u)/at(F3,u))
p=interp(xs[:3],[0,(1-u)/6,(r-u)*t])
eq(J(p,u)-A[4,4]*at(p,u),0)
assert gs[3]+gs[4]==0 and ws[3]+ws[4]==1
assert S.Matrix([[ws[i],gs[i]]for i in (3,4)]).det()==-1

d=[]
for j in range(6):
    seq=Ap(A,[w*x**j for w,x in zip(ws,xs)])
    d.append([red(a-w*x**(j+1)/(j+1)) for a,w,x in zip(seq,ws,xs)])
assert d[0]==d[1]==[0]*5 and d[2]==[red(q) for q in gs]
for j in (3,4):
    ix=list(range(1,j))
    dj=interp([xs[i] for i in ix],[red(d[j][i]/gs[i])for i in ix])
    assert all(red(q-g*at(dj,z))==0 for q,g,z in zip(d[j],gs,xs))
marks=[Ap(A,[z**j*g for z,g in zip(xs,gs)]) for j in range(3)]
assert all(red(q-g*at(m0,z))==0 for q,g,z in zip(marks[0],gs,xs))
m1=interp(xs[1:4],[red(marks[1][i]/gs[i]) for i in (1,2,3)])
assert all(red(q-g*at(m1,z))==0 for q,g,z in zip(marks[1],gs,xs))
T=marks[2]
sumT=red(T[3]+T[4])
beta1=J(L(sites,1),u)
eq(beta1,5*(11*r+5)/108)
eq(sumT,(1-u)*(1-r)*beta1/6)
assert sumT!=0
W=S.Matrix([[g,g*z,g*z*z,T[i]]for i,(g,z) in enumerate(zip(gs,xs))])
assert red(W[1:5,:].det())!=0
eta=red((d[5][3]+d[5][4])/sumT)
eta_poly=interp(xs[1:4],[red((d[5][i]-eta*T[i])/gs[i]) for i in (1,2,3)])
assert all(red(d0-g*at(eta_poly,z)-eta*Ti)==0 for d0,g,z,Ti in zip(d[5],gs,xs,T))
print("Both real embeddings: true four-donor return has 45 graded original reads and a live opposite G pool.")
print("The first physical copy has weight zero; the second has weight one; their physical T pool is nonzero and the four directions are independent.")
