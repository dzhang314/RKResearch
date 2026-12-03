import sympy as S
r,Y,v=S.symbols("r Y v")
q=S.Rational
P0=10*r*r-12*r+3
Q=S.Poly(P0,r,domain=S.QQ.frac_field(Y,v))
assert Q.is_irreducible
brackets=[(q(7,20),q(9,25)),(q(21,25),q(17,20))]
assert all(Q.eval(a)*Q.eval(b)<0 for a,b in brackets)
def red(F):
    n,d=S.fraction(S.cancel(F))
    a=S.Poly(n,r,domain=Q.domain).rem(Q)
    b=S.Poly(d,r,domain=Q.domain).rem(Q)
    return S.factor((a*b.invert(Q)).rem(Q).as_expr())
def eq(A,B):
    assert red(A-B)==0
def J(F,x):
    return sum(a*x**(k[0]+1)/(k[0]+1)for k,a in S.Poly(F,Y).terms())
def card(xs,i):
    return S.prod((Y-x)/red(xs[i]-x)for j,x in enumerate(xs) if i!=j)
def solve(xs,outs):
    return [red(sum(S.Poly(card(xs,i),Y).nth(j)*a for j,a in enumerate(outs)))
            for i in range(len(xs))]
def dot(a,b):
    return sum(x*y for x,y in zip(a,b))
def read(a,xs,j):
    return dot(a,[x**j for x in xs])
def Mp(A,p):
    return S.Matrix([red(a) for a in A*S.Matrix(p)])
z=q(6,5)-r
eq(z,(5*r-3)/(5*(2*r-1)))
for t in (r,z,r-1,z-1,r-z,2*r-1,5*r-2,10*r*r-15*r+6,30*r-11):
    assert red(t)!=0
xs=[S.Integer(0),S.Integer(1),r,z,S.Integer(1)]
w=S.Matrix([1,1,1,1,-q(1,2)])
g=S.Matrix([0,q(1,6),0,0,q(1,3)])
h=S.Matrix([0,0,(9-26*r)/120,(470*r-159)/3000,0])
l3=red(3*(r-1)*(r-2))
R2=solve(xs[:3],[r,r*r/2,r**3/3])
eq(R2[1]/6,h[2])
R3=solve(xs[:4],[z,z*z/2,z**3/3,z**4/4+l3*h[3]])
eq(R3[1]/6,h[3])
F4=S.prod(Y-a for a in xs[:4])
eq(J(F4,1),0)
gd=g[4]
R4=[(21*gd+1)/9,3*gd,(6*gd-1)*(5*r-11)/18,-5*(6*gd-1)*(r+1)/18,0]
V=S.Matrix([[0]*5,[q(1,2),q(1,2),0,0,0],R2+[0,0],R3+[0],R4])
assert V.is_lower
W=S.diag(*w)
A=W*V*W.inv()
Xmat=S.diag(*xs)
D=[Mp(A,[wi*xi**j for wi,xi in zip(w,xs)])-S.Matrix([red(wi*xi**(j+1)/(j+1))
    for wi,xi in zip(w,xs)])for j in range(6)]
G=D[2];H=Mp(A,G)-G/2;U=Mp(A,Xmat*H)
assert D[0]==D[1]==S.zeros(5,1)
assert all(red(a)==0 for a in G-W*g) and all(red(a)==0 for a in H-W*h)
assert G[1]+G[4]==0 and w[1]+w[4]==q(1,2)
assert red(H[2]*H[3])!=0
assert S.Matrix([[w[i],G[i]]for i in (1,4)]).det()!=0
assert all(red(a)==0 for a in Mp(A,Xmat*G)-G/2-H)
assert all(red(a)==0 for a in Mp(A,G)-G/2-H)
eq(U[4]/w[4],(6*gd-1)*(30*r-11)/720)
support=S.Matrix.hstack(G,H,Xmat*H,U)
assert red(support[1:5,:].det())!=0
d3=[red(t-q(3,2)*G[i]-l3*H[i])for i,t in enumerate(D[3])]
assert d3==[0]*5
def linear_ratio(P):
    return red((P[2]/H[2])*(Y-z)/(r-z)+(P[3]/H[3])*(Y-r)/(z-r))
L4=linear_ratio(D[4]-q(9,5)*G)
for i,xi in enumerate(xs):eq(D[4][i],q(9,5)*G[i]+H[i]*L4.subs(Y,xi))
M=Mp(A,H)
m0=linear_ratio(M)
for i,xi in enumerate(xs):eq(M[i],H[i]*m0.subs(Y,xi))
eta=red((D[5][4]-2*G[4])/U[4])
eq(eta,6*(6*r-5)/5)
L5=linear_ratio(D[5]-2*G-eta*U)
for i,xi in enumerate(xs):eq(D[5][i],2*G[i]+H[i]*L5.subs(Y,xi)+eta*U[i])
print("Both exact embeddings: every literal antecedent scalar and marked row passes; the G pair is independently live with zero G pool.")
print("Both exterior H entries and the additional return U are nonzero; the physical four-column rank is exact.")

ys=xs[:4]+[v]
row=solve(ys,[v**(j+1)/(j+1)for j in range(5)])
hs=list(h[:4])+[0]
Residue=red(dot(row,hs))
uv=dot(row,[x*hi for x,hi in zip(ys,hs)])
D5v=red(read(row,ys,5)-v**6/6-eta*uv)
eq(Residue,v**3*(30*r-11)*(v-1)**3/(12*(10*v*v-12*v+3)))
eq(D5v,v**3*(v-1)**3*(10*v*v-15*v+3)/(30*(10*v*v-12*v+3)))
eq(10*(v-r)*(v-z),10*v*v-12*v+3)
print("The separated live unmarked exterior fails the actual AH gate; the independent D5 comparison is replayed as well.")

q0,g0=S.symbols("q0 g0")
v0=(5*q0-3)/(5*(2*q0-1))
Z0=[0,1,q0,v0]
def lc0(xs,i):
    a=xs[i]
    return S.prod((Y-b)/(a-b)for j,b in enumerate(xs) if j!=i)
h20=q0**3/(36*(q0-1))
l0=3*(q0-1)*(q0-2)
h30=S.cancel(J(lc0(Z0,1),v0)/(6-l0*S.Poly(lc0(Z0,1),Y).nth(3)))
tar=[1,q(1,2),q(1,3)+g0,q(1,4)+q(3,2)*g0]
b2,b3=[sum(S.Poly(lc0(Z0,i),Y).nth(j)*a for j,a in enumerate(tar))for i in (2,3)]
assert S.cancel(b2*h20+b3*h30-(6*g0-1)*(10*q0*q0-12*q0+3)**2/
                (432*(q0-1)**2*(5*q0-2)*(10*q0*q0-15*q0+6)))==0
print("The moving delayed-return original marked contact factors as the exact quadratic square.")
