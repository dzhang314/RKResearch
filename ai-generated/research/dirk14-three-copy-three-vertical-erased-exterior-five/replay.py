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

u=S.Integer(-1)
v=5*(r+1)/6
xs=[S.Integer(0),S.Integer(1),r,u,v]
assert all(red(xs[i]-xs[j])!=0 for i in range(5) for j in range(i))
t=(7*r-65)/360
assert red(t)!=0
eq(t,r**3*(r-2)*(u-1)/(6*(r-u)*(2*r-1)))
ws=[1,1,1,0,1]
gs=[0,S.Rational(1,6),t,1,0]
a=red((r**3/6-t)/(r-1)); b=red((r**3/3-r*r/2+t)/(r*(r-1)))
A=S.zeros(5,5)
A[1,0]=A[1,1]=S.Rational(1,2)
A[2,0],A[2,1],A[2,2]=red(r-a-b),a,b
m0=interp(xs[1:3],[S.Rational(1,2),red(a/(6*t)+b)])
A[3,0],A[3,1],A[3,2]=red(1/r),red(-1/(r-1)),red(1/(r*(r-1)))
A[3,3]=red(at(m0,u)-A[3,1]/6-A[3,2]*t)
sites=[xs[j] for j in (0,1,2,4)]
betas=[J(L(sites,i),v) for i in range(4)]
for j,beta in zip((0,1,2,4),betas):
    A[4,j]=beta
A[4,3]=red(-A[4,1]/6-A[4,2]*t)
assert A.is_lower and A[3,0]!=0 and A[4,3]!=0 and ws[3]==0
eq(A[4,4],0)
eq(A[4,1],5*(11*r+5)/108)
eq(A[4,2],5*(5*r+11)/108)
eq(J(S.prod(Y-z for z in sites),v),0)
eq((1-u)*A[4,1]/6+(r-u)*A[4,2]*t,0)

d=[]
for j in range(6):
    rows=Ap(A,[w*x**j for w,x in zip(ws,xs)])
    d.append([red(a-w*x**(j+1)/(j+1)) for a,w,x in zip(rows,ws,xs)])
assert d[0]==d[1]==[0]*5 and d[2]==[red(q) for q in gs]
for j in (3,4):
    ix=list(range(1,j))
    dj=interp([xs[i] for i in ix],[red(d[j][i]/gs[i]) for i in ix])
    assert all(red(q-g*at(dj,z))==0 for q,g,z in zip(d[j],gs,xs))
assert d[3][3]==red(1+r)
assert d[4][3]==red(1+r+r*r)
marks=[Ap(A,[z**j*g for z,g in zip(xs,gs)]) for j in range(3)]
assert all(red(q-g*at(m0,z))==0 for q,g,z in zip(marks[0],gs,xs))
m1=interp(xs[1:4],[red(marks[1][i]/gs[i]) for i in (1,2,3)])
assert all(red(q-g*at(m1,z))==0 for q,g,z in zip(marks[1],gs,xs))
T=marks[2]
eq(T[4],(20-31*r)/81)
assert red(T[4])!=0
assert 20-31*brackets[0][1]>0 and 20-31*brackets[1][0]<0
W=S.Matrix([[g,g*z,g*z*z,T[i]] for i,(g,z) in enumerate(zip(gs,xs))])
assert red(W[1:5,:].det())!=0
eta=red(d[5][4]/T[4])
eta_poly=interp(xs[1:4],[red((d[5][i]-eta*T[i])/gs[i]) for i in (1,2,3)])
assert all(red(d0-g*at(eta_poly,z)-eta*Ti)==0 for d0,g,z,Ti in zip(d[5],gs,xs,T))
print("Both isolated real embeddings: all 45 literal original graded reads on the five raw rows pass.")
print("Physical erased donor retained; the new exterior grade direction (20 - 31r)/81 has opposite nonzero signs, and the four-way physical rank is exact.")
