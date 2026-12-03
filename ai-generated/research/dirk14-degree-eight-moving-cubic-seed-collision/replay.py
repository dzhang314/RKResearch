import sympy as S
T,o,z,v=S.symbols('T o z v')
x,y=S.Rational(2,5),S.Rational(4,5)
P=16+(1152*o-192)*T+(480-3840*o)*T**2+(2880*o-320)*T**3
P3=S.Poly(P,T).nth(3)
I=lambda p:S.Poly(p,T,domain=S.QQ.frac_field(o,z,v)).integrate().as_expr()
J=lambda p,s=1:I(p).subs(T,s)
H=lambda a:mu*P.subs(T,a)
mu=x**3/(6*P.subs(T,x)); hy=H(y)
tap=(hy-y**3/6)/(x*(x-y))
dy=y/2-x*tap/y
bH=S.factor(((tap*H(x)+dy*hy)/hy-x/2)/(y-x))
bR=S.factor((((x+y)*hy+y**3*(y-2*x)/12)/hy-3*x/2)/(y-x))
k=S.factor(bH+S.Rational(1,3)-mu*P3*bR)
eta=J(T**3*P)
eps=S.factor(-k*eta/(P3*(k-S.Rational(7,12))))
S4=lambda t:H(t)*(x/2+bH*(t-x))
R3=lambda t:H(t)*(3*x/2+bR*(t-x))
ot=lambda t:(J(P,t)+S.Poly(P,T).nth(2)*H(t)+P3*R3(t)-S4(t)/mu)/16
M=S.factor(-((z**4/4+R3(z))-(x+y+z)*(z**3/3+H(z))+(x*y+(x+y)*z)*z*z/2-x*y*z*z)/(x*y*z)-ot(z))
F=(T-x)*(T-y)*(T-z)*(T-v)
B1=S.expand(J((1-T)*F)-o*F.subs(T,0));B2=S.expand(J(T*(1-T)*F))
U=I(T*P);numW=B2-eps
Wb=(B1*T-numW)*F
T0=F.subs(T,0)*I(P)/16 + (1-T)*F/2-I(F)
rem=lambda W:S.Poly(W,T,domain=S.QQ.frac_field(o,z,v)).rem(S.Poly(P,T,domain=S.QQ.frac_field(o,z,v)))
rows=[[S.factor(Q.nth(j))for j in range(3)]for Q in map(rem,(U,Wb,T0))]
det=S.factor(S.Matrix(rows).det())

from flint import arb,ctx
ctx.dps=130
Q=S.Rational
Z,O=arb(0),arb(1)
def bb(a):
    q=Q(a)
    return arb(int(q.p))/int(q.q)
def nz(a):
    assert 0 not in a,a
    return a
def dot(a,b):
    return sum((x*y for x,y in zip(a,b,strict=True)),start=Z)
def tr(A):
    return [list(L)for L in zip(*A,strict=True)]
def solve(A,b):
    W=[list(L)+[x]for L,x in zip(A,b,strict=True)]
    n=len(W)
    for j in range(n):
        R=[i for i in range(j,n)if 0 not in W[i][j]]
        assert R
        k=max(R,key=lambda i:abs(W[i][j]).lower())
        W[j],W[k]=W[k],W[j]
        a=nz(W[j][j])
        W[j]=[x/a for x in W[j]]
        for i in range(n):
            if i!=j:
                a=W[i][j]
                W[i]=[x-a*y for x,y in zip(W[i],W[j],strict=True)]
    return [L[-1]for L in W]
def norm(A):
    return max((sum((abs(a).upper()for a in L),start=Z)for L in A),key=lambda a:a.upper())
def invert(A):
    return tr([solve(A,[O if i==j else Z for i in range(len(A))])for j in range(len(A))])
def box(a,r):
    return bb(a)+arb(0,bb(r).upper())
def mid(x):
    return Q(x.mid().str(82,radius=False))
def mat(A,B):
    return [[dot(L,R)for R in tr(B)]for L in A]
G0,G1,G2=[S.cancel(p).as_numer_denom()[0]for p in (M,det,numW-z*B1)]
assert S.expand(B1+(96*o*v*z-13*v*z+v+z)/300)==0
assert S.expand(J((T-1)*F)-o*((T-1)*F).subs(T,0)+B1)==0

args=(o,z,v)
shift=list(map(Q,(".0865",".135","1.045")))
def compilep(poly):
    P=S.Poly(S.expand(poly.subs({a:a+h for a,h in zip(args,shift,strict=True)},simultaneous=True)),*args)
    A=[(k,bb(a))for k,a in P.terms()]
    deg=[max(k[j]for k,a in A)for j in range(3)]
    def run(X):
        X=[a-bb(h)for a,h in zip(X,shift,strict=True)]
        V=[[x**j for j in range(d+1)]for x,d in zip(X,deg,strict=True)]
        return sum((c*V[0][k[0]]*V[1][k[1]]*V[2][k[2]]for k,c in A),start=Z)
    return run
Fcts=[compilep(P)for P in (G0,G1,G2)]
Grad=[[compilep(S.diff(P,a))for a in args]for P in (G0,G1,G2)]
m1=compilep(B1)
def f(X,n=2):
    return [S(X)for S in Fcts[:n]]
def jac(X,n=2):
    return [[S(X)for S in L]for L in Grad[:n]]
def jag(A):
    return [L[1:]for L in A]
def diffmat(L):
    return [[(O if i==j else Z)-a for j,a in enumerate(R)]for i,R in enumerate(L)]
def newton(u,c,n=4):
    c=list(map(Q,c))
    for i in range(n):
        X=list(map(bb,[u]+c))
        d=solve(jag(jac(X)),f(X))
        c=[a-mid(b)for a,b in zip(c,d,strict=True)]
    return c
def guards(X):
    a,b,c=X
    assert bb(".124")<b<bb(".145") and bb("1.028")<c<bb("1.065")
    assert bb("-.0020")<m1(X)<bb("-.0015")
    for t in (9*a-1,32*a-3,48*a-7,16128*a*a-3720*a+217,
              16*a-1,2880*a-320,16+(1152*a-192)*bb(x)+(480-3840*a)*bb(x)**2+(2880*a-320)*bb(x)**3,
              16+(1152*a-192)*bb(y)+(480-3840*a)*bb(y)**2+(2880*a-320)*bb(y)**3):
        nz(t)
start,stop,step=Q(".08750"),Q(".08577"),Q(".000010")
radius=Q(".00040")
g0=[Q(".124837583367914"),Q("1.06405765087086")]
u=start
old=None
count=0
while u>stop:
    a=max(stop,u-step)
    h=(a+u)/2
    p=newton(h,g0)
    B=[box(h,(u-a)/2)]+[box(x,radius)for x in p]
    guards(B)
    D=jac(B)
    pre=invert(jag(jac([bb(h)]+list(map(bb,p)))))
    pre=[[bb(mid(t))for t in L]for L in pre]
    W=norm(diffmat(mat(pre,jag(D))))
    E=max((abs(dot(L,f([bb(h)]+list(map(bb,p))))).upper()+
           abs(dot(L,[R[0]for R in D])).upper()*bb((u-a)/2)
           for L in pre),key=lambda x:x.upper())
    shrink=(E+W*bb(radius)).upper()
    assert W<bb(".3") and shrink<bb(radius), (u,W,shrink)
    if old is None:
        for a0,b0 in zip(g0,p,strict=True):
            assert abs(a0-b0)<radius
        # Contains both previously pinned starting root brackets, not just their midpoints.
        assert all(abs(bb(p[i])-box(Q(str(c)),Q("3e-10"))).upper()<bb(radius)
            for i,c in enumerate((.12483758337,1.06405765087)))
    else:
        prev,prevshrink=old
        assert max(abs(x-y)for x,y in zip(prev,p,strict=True))+prevshrink<bb(radius),u
    old=(p,shrink)
    g0=p
    u=a
    count+=1
assert count==173
print("173 overlapping uniform seed-root tubes; M1 stays strictly negative along the selected primitive branch.")

center=list(map(Q,[
    "0.08577126113418252580940248140820537097718142966469363702642738723",
    "0.1444205175383697285290404985857981931998937653089145338397490352",
    "1.028863008246455675734160040694410522541521261103698421715170416",
]))
radius_collision=Q("1e-46")
X=list(map(bb,center))
B=[box(a,radius_collision)for a in center]
pre=[[bb(mid(t))for t in L]for L in invert(jac(X,3))]
assert norm(diffmat(mat(pre,jac(B,3))))<bb(".25")
assert all(abs(dot(L,f(X,3))).upper()<bb(radius_collision/2)for L in pre)
assert bb(stop)<B[0]<bb(stop+step)
assert all(abs(y-bb(a)).upper()<bb(radius)for a,y in zip(g0,B[1:],strict=True))
guards(B)
assert bb("-.001551")<m1(B)<bb("-.001549")
U=jac(B,3)
r=solve(jag(U[:2]),[-L[0]for L in U[:2]])
D=dot(U[2],[O]+r)
nz(D)
print("Exact locally transverse z=w on that branch, with nonzero original seed moment numerator -M1.")
