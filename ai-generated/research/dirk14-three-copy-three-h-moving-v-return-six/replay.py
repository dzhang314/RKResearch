"""Literal moving six rows with three H support labels and a genuine H pair."""
import sympy as S

t,r,Y,p=S.symbols("t r Y p")
R=S.Rational
Q=S.Poly(t*t-3*t+1,t,domain=S.QQ)
assert Q.is_irreducible
F=S.QQ.frac_field(r,Y,p)
Q=Q.set_domain(F)


def red(f):
    n,d=S.fraction(S.cancel(f))
    a=S.Poly(n,t,domain=F).rem(Q)
    b=S.Poly(d,t,domain=F).rem(Q)
    return S.factor((a*b.invert(Q)).rem(Q).as_expr())


def eq(a,b):
    c=red(a-b)
    assert c==0,c


def dot(a,b):
    assert len(a)==len(b)
    return red(sum(x*y for x,y in zip(a,b)))


def J(f,u):
    return red(sum(a*u**(j[0]+1)/(j[0]+1) for j,a in S.Poly(f,Y).terms()))


def card(sites,i):
    return S.prod((Y-u)/red(sites[i]-u) for j,u in enumerate(sites) if i!=j)


def coeff(f,j):
    return S.Poly(f,Y).nth(j)


def interp(sites,values):
    assert len(sites)==len(values)
    return dot([card(sites,i) for i in range(len(sites))],values)


def moment_row(sites,d):
    assert len(sites)==len(d)
    return [dot([coeff(card(sites,i),j) for j in range(len(sites))],d)
            for i in range(len(sites))]


def acted(M,x):
    return S.Matrix([red(u) for u in M*S.Matrix(x)])


def inst(f,u):
    return red(f.subs(Y,u))


brackets=[(R(19,50),R(39,100)),(R(261,100),R(263,100))]
assert all(Q.eval(a)*Q.eval(b)<0 for a,b in brackets)
for a in (t,t-1,t+1,2*t-1,t-2,2*t-3):
    assert red(a)!=0
z=t*r
v=(t+1)*r
sites=[S.Integer(0),S.Integer(1),r,z,v]
assert all(red(a-b)!=0 for i,a in enumerate(sites) for b in sites[i+1:])
X=sites+[v]
w=S.Matrix([1,1,1,1,1,-R(1,4)])
g=S.Matrix([0,R(1,6),0,0,0,0])
hr=r**3/(36*(r-1))
hz=red(z**3*(2*r-z)/(36*(1-r)*(r-2*z)))
hv=5*r**3*(t-1)/(36*(r-1))
h=S.Matrix([0,0,hr,hz,hv,2*hv])
assert red(hr*hz*hv)!=0
ell=[S.Integer(0)]*3+[3*(r-1)*(r-2)]
k=[S.Integer(0),S.Integer(0),S.Integer(1),R(3,2),R(9,5),S.Integer(2)]
R0=[0]*6
R1=[R(1,2),R(1,2),0,0,0,0]
R2=moment_row(sites[:3],[r,r**2/2,r**3/3])+[0,0,0]
R3=moment_row(sites[:4],[z,z**2/2,z**3/3,z**4/4+ell[3]*hz])+[0,0]
eq(R2[1],6*hr)
eq(R3[1],6*hz)
old=[R0,R1,R2,R3]
ell.append(interp(sites[2:4],
    [red((dot(old[i],[a**4 for a in X])-X[i]**5/5)/h[i]) for i in (2,3)]))
m0=interp(sites[2:4],[red(dot(old[i],list(h))/h[i]) for i in (2,3)])
assert S.Poly(ell[4],Y).degree()<=1 and S.Poly(m0,Y).degree()<=1


def totals(q):
    return moment_row(sites,[v**(j+1)/(j+1)+q*inst(ell[j],v) for j in range(5)])


# At this genuine original AG pole neither a division by the
# pivot nor extension from nearby parameter values is used.
C1=card(sites,1)
eq(J(C1,v),0)
eq(6-dot([coeff(C1,j) for j in range(5)],[inst(ell[j],v) for j in range(5)]),0)
probe=totals(p)
eq(probe[1],6*p)
eq(dot(probe,list(h[:4])+[p])-p*inst(m0,v),
    -3*(r-1)*(2*t-3)*(p-hv)**2/(5*r**2))
R4=totals(hv)+[0]
prefix=old+[R4]
ell.append(interp(sites[2:5],
    [red((dot(prefix[i],[a**5 for a in X])-X[i]**6/6)/h[i]) for i in (2,3,4)]))
m1=interp(sites[2:5],
    [red(dot(prefix[i],[a*b for a,b in zip(X,h)])/h[i]) for i in (2,3,4)])
assert S.Poly(ell[5],Y).degree()<=2 and S.Poly(m1,Y).degree()<=2

T=totals(2*hv)
d=red((2*hv*inst(m0,v)-dot(T,list(h[:5])))/hv)
eq(d,0)
R5=[-r*(20*r*t-20*r-23*t+37)/12,
    5*r**3*(t-1)/(3*(r-1)),
    -5*r*(5*r*t-3*r-t-1)/(12*(r-1)),
    -5*r*(t-11)/12,
    -r*(t+1)/12,0]
for a,b in zip(R5,T[:4]+[T[4]-d,d]):
    eq(a,b)
V=S.Matrix(prefix+[R5])
W=S.diag(*w)
A=W*V*W.inv()
assert A.is_lower
assert red(A[5,4])!=0 and A[5,5]==0
Yd=S.diag(*X)
C=[S.Matrix([red(wi*x**j) for wi,x in zip(w,X)]) for j in range(7)]
D=[acted(A,C[j])-C[j+1]/(j+1) for j in range(6)]
G=D[2]
AG=acted(A,G)
H=AG-G/2
for i in range(6):
    eq(G[i],w[i]*g[i])
    eq(H[i],w[i]*h[i])
for j in range(6):
    for i,u in enumerate(X):
        eq(D[j][i],G[i]*k[j]+H[i]*inst(ell[j],u))
AH,AYH,AYG=acted(A,H),acted(A,Yd*H),acted(A,Yd*G)
for i,u in enumerate(X):
    eq(AG[i],G[i]/2+H[i])
    eq(AYG[i],G[i]/2+H[i])
    eq(AH[i],H[i]*inst(m0,u))
    eq(AYH[i],H[i]*inst(m1,u))
eq(H[4]+H[5],hv/2)
eq(w[4]+w[5],R(3,4))
assert red(G[1]*(H[4]+H[5]))!=0
assert red(S.Matrix.hstack(*C[:5],H).det())!=0
assert red(S.Matrix.hstack(G,H,Yd*H,Yd**2*H)[1:5,:].det())!=0
print("Both real embeddings: the actual weighted lower six rows pay all 60 original scalar and marked component comparisons.")
print("The first v row solves the undivided AG pole and exact nonzero height square; the second v row has live previous-copy tap and zero self.")
print("The two individually live v weights have total 3/4 and nonzero actual H pool h_v/2; the actual G and both measurement minors are live.")
