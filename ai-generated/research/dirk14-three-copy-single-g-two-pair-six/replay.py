"""A literal weighted six-row fixture; no final scalar or order claim."""
import sympy as S

x,Y,h=S.symbols("x Y h")
R=S.Rational
Q=S.Poly(x*x-3*x+1,x,domain=S.QQ)
F=S.QQ.frac_field(Y,h)
assert Q.is_irreducible
Q=Q.set_domain(F)


def red(f):
    n,d=S.fraction(S.cancel(f))
    a=S.Poly(n,x,domain=F).rem(Q)
    b=S.Poly(d,x,domain=F).rem(Q)
    return S.factor((a*b.invert(Q)).rem(Q).as_expr())


def eq(a,b):
    assert red(a-b)==0, (a,b,red(a-b))


def dot(a,b):
    assert len(a)==len(b)
    return red(sum(S.sympify(u)*v for u,v in zip(a,b)))


def J(f,t):
    return red(sum(a*t**(k[0]+1)/(k[0]+1) for k,a in S.Poly(f,Y).terms()))


def card(sites,i):
    return S.prod((Y-t)/red(sites[i]-t) for j,t in enumerate(sites) if i!=j)


def fit(sites,targets):
    assert len(sites)==len(targets)
    return [dot([S.Poly(card(sites,i),Y).nth(j) for j in range(len(sites))],targets)
            for i in range(len(sites))]


def interp(sites,values):
    assert len(sites)==len(values)
    return dot([card(sites,i) for i in range(len(sites))],values)


def vm(A,v):
    return S.Matrix([red(t) for t in S.Matrix(A)*S.Matrix(v)])


brackets=[(R(19,50),R(39,100)),(R(261,100),R(263,100))]
assert brackets[0][1]<brackets[1][0]
assert all(Q.eval(a)*Q.eval(b)<0 for a,b in brackets)
y=x+1
sites=[S.Integer(0),S.Integer(1),x,y]
assert all(red(u-v)!=0 for i,u in enumerate(sites) for v in sites[i+1:])
assert all(red(t)!=0 for t in (x-2,2*x-1,33-12*x,x+1,3*x-1))
X=[sites[i] for i in (0,1,2,1,3,3)]
w=S.Matrix([1,1,1,-R(1,2),1,-R(1,2)])
g=S.Matrix([0,R(1,6),0,R(1,3),0,0])
sy=red(-5*(3*x-1)/36)
s=S.Matrix([0,R(1,12),(5*x-2)/36,(2*x+5)/36,sy,2*sy])
assert all(t!=0 for t in w)
assert red(s[2]*s[4])!=0 and red(s[5]-s[4])!=0
R0=[0]*6
R1=[R(1,2),R(1,2),0,0,0,0]
R2=fit(sites[:3],[x,x*x/2,x**3/3])+[0,0,0]
t=fit(sites[:3],[1,R(1,2),R(1,3)+g[3]])
u=red((s[3]-t[1]*g[1])/(g[3]-g[1]))
eq(u,(x-1)/(2*(x-2)))
R3=[t[0],t[1]-u,t[2],u,0,0]
ell3=red(3*(x-1)*(x-2))
eq(ell3,3)


def exterior(height):
    t=fit(sites,[y,y*y/2,y**3/3,y**4/4+ell3*height])
    d=red((height-t[1]*g[1])/(g[3]-g[1]))
    return [t[0],t[1]-d,t[2],d,t[3],0]


R4=exterior(sy)
R5=[(x+1)/4,5*(5*x+1)/6,5*(3*x-1)/12,-5*(11*x-1)/12,-(x+1)/12,0]
V=S.Matrix([R0,R1,R2,R3,R4,R5])
assert V.is_lower and V[5,5]==0
W=S.diag(*w)
A=W*V*W.inv()
Yd=S.diag(*X)
C=[S.Matrix([red(wi*xi**j) for wi,xi in zip(w,X)]) for j in range(7)]
D=[vm(A,C[j])-C[j+1]/(j+1) for j in range(6)]
G=vm(A,C[2])-C[3]/3
Ss=vm(A,G)
assert all(red(t)==0 for t in G-W*g) and all(red(t)==0 for t in Ss-W*s)

K={}
E={}
for j in (0,1,2):
    K[j]=S.Integer(j==2)
    E[j]=S.Integer(0)
M=S.Matrix([[G[i],Ss[i]] for i in (1,3)])
assert red(M.det())!=0
def dual_pair(v):
    return vm(M.inv(),[v[i] for i in (1,3)])
for j in (3,4,5):
    kj,lj=dual_pair(D[j])
    K[j]=kj
    ii=[1,2,4][:j-2]
    E[j]=interp([X[i] for i in ii],[lj]+[red(D[j][i]/Ss[i]) for i in ii[1:]])
    assert S.Poly(E[j],Y).degree()<=j-3
eq(E[3],3)
for j in range(6):
    for i in range(6):
        eq(D[j][i],G[i]*K[j]+Ss[i]*E[j].subs(Y,X[i]))
for i in range(6):
    eq(vm(A,Yd*G)[i],Ss[i])
mark={}
for j in range(2):
    actual=vm(A,(Yd**j)*Ss)
    aj,mj=dual_pair(actual)
    ii=[1,2,4][:j+2]
    mj=interp([X[i] for i in ii],[mj]+[red(actual[i]/Ss[i]) for i in ii[1:]])
    assert S.Poly(mj,Y).degree()<=j+1
    mark[j]=(aj,mj)
    for i in range(6):
        eq(actual[i],aj*G[i]+Ss[i]*mj.subs(Y,X[i]))
eq(E[4],R(6,5)*(3*Y+2*y))
eq(E[5],6*(Y**2+2*x))
eq(mark[0][1],(-3*Y+4*y)/6)
eq(mark[1][1],(-3*Y**2+3*Y*x+3*Y-x+1)/3)
assert red(S.Matrix.hstack(*C[:4],G,Ss).det())!=0
assert red(S.Matrix.hstack(G,Ss,Yd*Ss,Yd*Yd*Ss)[1:5,:].det())!=0
eq(G[1]+G[3],0)
eq(Ss[4]+Ss[5],0)
eq(Ss[1]+Ss[3],(1-2*x)/72)
assert red(Ss[1]+Ss[3])!=0
eq(w[1]+w[3],R(1,2))
eq(w[4]+w[5],R(1,2))
print("Both real embeddings: six lower triangular physical rows, all 60 original scalar and marked component checks.")
print("Both repeated pairs have live individual scalar weights and scalar pool 1/2; G pool at 1 and S pool at x+1 vanish.")
print("The actual degree-three scalar-plus-two-mark measurement determinant and four-column dual determinant are nonzero.")

# The first x+1 occurrence is a genuine original scalar pole,
# not a row defined by cancellation of a rational interpolation formula.
P=Y*(Y-1)*(Y-x)*(Y-y)
eq(J(P,y),0)
eq(S.Poly(P,Y).nth(3)*E[3]+E[4].subs(Y,y),0)
eq(dot(exterior(h),list(s[:4])+[h,0])-h*mark[0][1].subs(Y,y),
   (33-12*x)*(h-sy)**2/5)
print("The first exterior x+1 has a vanishing original quartic primitive and pivot; its original AS comparison fixes its height by a nonzero square.")
