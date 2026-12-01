"""Exact real dense-five early chronology gates, in characteristic zero."""
import sympy as S
from sympy.polys.fields import field

K,b,j,c,y=field("b j c y",S.QQ)
o,z=K(1),K(0)
def add(f,g,s=o):
    n=max(len(f),len(g))
    return [a+s*b for a,b in zip(f+[z]*(n-len(f)),g+[z]*(n-len(g)))]
def scale(f,k):return [k*a for a in f]
def mul(f,g):
    ans=[z]*(len(f)+len(g)-1)
    for i,a in enumerate(f):
        for k,b in enumerate(g):ans[i+k]+=a*b
    return ans
def nodal(xs):
    f=[o]
    for x in xs:f=mul(f,[-x,o])
    return f
def at(f,x):
    a=z
    for d in reversed(f):a=x*a+d
    return a
def I(f):return [z]+[p/(i+1)for i,p in enumerate(f)]
def interp(xs,ys):
    p=[z]*len(xs)
    for i,x in enumerate(xs):
        q=nodal(xs[:i]+xs[i+1:])
        p=add(p,scale(q,ys[i]/at(q,x)))
    return p

U=b*b-b-2*j
Z=b*b-2*j
B=2*b**4-4*b**3-5*b*b*j+2*b*b+8*b*j+2*j*j-3*j
T=b**5*c-2*b**4*c-2*b**3*c*j+b**3*c+b**3*j+4*b*b*c*j-b*b*j-2*b*c*j-2*b*j*j+2*c*j*j
D=[-o/2,-Z/2]
E=interp([o,b],[2*o/3,(j-b**3/3)/D[1]])
F=interp([o,b],[z,-j/(2*D[1])])
def taps(c,D):
    v=(c**3/3+at(E,c)*D-c*c/2-D)/(b*(b-1))
    return c*c/2+D-b*v,v
def err(D):
    u,v=taps(c,D)
    return -u/2+v*(-Z/2)-at(F,c)*D
slope=err(o)-err(z)
assert slope==-T/(3*b*(b-1)**2*Z)
assert err(z)==-c*c*(c*U+3*j)/(6*b*(b-1))
bs,js,cs=(v.as_expr()for v in (b,j,c))
def eq(a,b):assert S.cancel(a-b)==0,(a,b)
eq(T.as_expr().subs(js,cs*bs*(1-bs)/(3-2*cs)),
    -6*bs**2*cs*(bs-1)**2*(bs-cs)*(cs-1)/(2*cs-3)**2)
eq(err(o).as_expr().subs(cs,0),(-j*U/(3*(b-1)**2*Z)).as_expr())

dc=-err(z)/slope
assert dc==-c*c*(b-1)*Z*(c*U+3*j)/(2*T)
u,v=taps(c,dc)
labels=[o,b,c]
Q=interp(labels,D+[dc])
G=interp(labels,[(-o/4)/D[0],(j-b**4/4)/D[1],(u+b**3*v-c**4/4)/dc])
H=interp(labels,[z,(-j/2)/D[1],(-u/2+b*v*D[1])/dc])
P=add(I([z]+Q),mul(Q,add(add([Q[0]],scale(E,Q[1])),add(scale(G,Q[2]),H,-o))))
q=add(Q,scale(nodal(labels),Q[0]/(b*c)))  # equals literal d on 0,1,b,c
assert at(q,z)==0 and all(at(q,x)==at(Q,x)for x in labels)
R=add(I(q),mul(Q,add(add([q[1]],scale(E,q[2])),add(scale(G,q[3]),F,-o))))
p4,p3=P[4],P[3]+(1+b+c)*P[4]
r4,r3=R[4],R[3]+(1+b+c)*R[4]
assert P==mul(nodal(labels),[p3,p4])
assert R==mul(nodal(labels),[r3,r4])
assert p4*r3-r4*p3==c*j**6*U**3*(c*B+2*j*U)/(6*b*(b-1)**4*Z*(c*U+3*j)*T**3)
root=(-2*j*U/B).as_expr()
def on(p):return S.cancel(p.as_expr().subs(cs,root))
assert all(on(v)!=0 for v in (c-1,c-b,c,T,c*U+3*j))
assert on(p3+c*p4)==0
d1=b**3-2*b*j-b+4*j
d2=4*b**4-8*b**3-7*b*b*j+4*b*b+16*b*j-2*j*j-9*j
V=b*b-2*j-1
eq(on(p4)*(2*(b-1)**3*Z*d1*d1*d2).as_expr(),(j*U*V*B*B).as_expr())
den=(b-1)*d1
for qi,a in zip(Q,(2*j*U,-3*j*V,-U*V/2)):eq(on(qi)*den.as_expr(),a.as_expr())
eq(d1.as_expr().subs(js,(bs*bs-1)/2),4*((bs*bs-1)/2))
eq((2*j*U+den/2).as_expr().subs(js,(bs*bs-1)/2),0)
print("regular labels: true affine tap/singular branch, gate determinant, forced repeat and constant-Q escape closure")

# Both dirty-zero placements, using the same actual P gate and pure alias instead of q.
j,b,c,X,Y=S.symbols("j b c X y")
r=S.Rational
def zero_check(rows,labels,d):
    L=S.Matrix([row+[0]*(4-len(row))for row in rows])
    C=S.diag(*labels)
    D=S.Matrix(d)
    cp=lambda n:S.Matrix([x**n for x in labels])
    actual=(L*cp(2)-cp(3)/3,L*D,L*cp(3)-cp(4)/4,L*C*D)
    def interp(n,ys):return S.cancel(S.interpolate(list(zip(labels[1:1+n],ys)),X))
    Q=interp(3,d[1:])
    E,F,G,H=[interp(k,[v[i]/D[i]for i in range(1,1+k)])for k,v in zip((2,2,3,3),actual)]
    for w,s in zip((E,F,G,H),actual):
        for i in range(1,4):eq(s[i],w.subs(X,labels[i])*D[i])
    coeff=lambda p,k:S.Poly(p,X).nth(k)
    N=S.prod(X-u for u in labels[1:])
    P=S.integrate(X*Q,(X,0,Y))+(Q*(coeff(Q,0)+coeff(Q,1)*E+coeff(Q,2)*G-H)).subs(X,Y)
    R=S.integrate(N,(X,0,Y))+(Q*(coeff(N,1)+coeff(N,2)*E+coeff(N,3)*G)).subs(X,Y)
    return Q,S.cancel(P/N.subs(X,Y)),S.cancel(R/N.subs(X,Y))

D=c*c-3*c/2
u=3*c*(c-1)/2
v=((c-1)*D/2+u/2)/j
Q,P,R=zero_check([[],[1],[-j,j],[c-u-v,u,v]],[0,1,0,c],[0,-r(1,2),j,D])
P=S.Poly(S.cancel(-12*c*c*(2*c-3)*P),Y)
R=S.Poly(S.cancel(-12*c*(2*c-3)*R),Y)
assert P.degree()==R.degree()==1
eq(P.nth(1)*R.nth(0)-R.nth(1)*P.nth(0),-12*c*c*j*(2*c-3)*(2*c*j-3*c-4*j))
eq(R.as_expr().subs(j,3*c/(2*(c-2))),3*c*(Y-c)*(4*c-5)/(c-2))
q=Q.subs({j:-r(5,2),c:r(5,4)})
eq(q,-X*X+3*X-r(5,2))
eq(S.integrate(X*q,(X,0,Y)),-Y*Y*((Y-2)**2+1)/4)
for j0,E0,d0,sa,sb,answer in [
        ((b*b-b)/2,(3-2*b)/3,-b/2,-12*b*b/j,12*b,4*b*Y),
        (0,0,-b*b/2,12*b*b/j,-12*b,-3*b*Y)]:
    v=(E0-1)*j/(b*(b-1))
    u=j-b*v
    Q,P,R=zero_check([[],[1],[b-j0,j0],[-u-v,u,v]],[0,1,b,0],[0,-r(1,2),d0,j])
    eq(sa*P+sb*R,answer)
print("both dirty-zero positions, including old j=0, plus exceptional first-clean sign prove all-four-before-clean impossible")
