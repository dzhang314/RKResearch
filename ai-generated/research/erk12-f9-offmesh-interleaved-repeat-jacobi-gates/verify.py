"""Exact original low-row and high moment checks for the written gate argument."""
import sympy as s
q=s.Rational
Y,ss,t,r=s.symbols('Y s t r')
def I(P):return s.Poly(P,Y).integrate().as_expr()
def ev(P,x):return P.subs(Y,x)
def z(P):assert s.cancel(P)==0,s.factor(P)
def eq(x,y):z(x-y)
def fit(pairs):
    return sum(a*s.prod((Y-y)/(x-y)for y,_ in pairs if y!=x)for x,a in pairs)
alpha=t/(2*(t-2*ss))
ds=ss*(2*ss-t)/(2*(t-2))
do=t*t*(2*ss-t)/(2*(4*ss*t-6*ss-3*t*t+4*t))
eta=q(2,3)+alpha*(4*ss/3-2)
e=q(2,3)+eta*(Y-1)
Lc=ss*ss/2+ds
p=(t**3/3+ev(e,t)*do-t*t/2-do)/(ss*(ss-1))
p0=t*t/2+do-ss*p
z(-p0/2+p*ds-alpha*(t-1)*do)
G=fit([(1,q(1,2)),(ss,(Lc-ss**4/4)/ds),(t,(p0+p*ss**3-t**4/4)/do)])
H=fit([(1,0),(ss,-Lc/(2*ds)),(t,(-p0/2+ss*ds*p)/do)])
D0=s.symbols('d_t')
# Solve the true two pure reads, then the true Ld equation for the change d_t-do.
pp=s.factor((ev(e,t)-1)/(ss*(ss-1)))
qq=t*(t-1)/(ss*(ss-1))
pivot=s.factor(do+t/2-(ss/2+ds)*qq)
drt=s.factor((alpha*(t-1)+q(1,2)-(ss/2+ds)*pp)/pivot)
drs=s.factor(pp-qq*drt)
dr1=s.factor(1-ss*drs-t*drt)
for U,V in (([1,ss,t],1),([1,ss**2,t**2],ev(e,t)),
            ([-q(1,2),ds,do],alpha*(t-1)),
            ([1,ss**3,t**3],ev(G,t)),
            ([-q(1,2),ss*ds,t*do],ev(H,t))):
    z(sum(x*y for x,y in zip(U,[dr1,drs,drt],strict=True))-V)
Qd=Y*(Y-t)*(2*Y-t)/(2*(t-2))
F4=Y*(Y-1)*(Y-ss)*(Y-t)
eq(ev(Qd,1),(1-t)*(-q(1,2)))
eq(ev(Qd,ss),(ss-t)*ds)
eq(ev(Qd,t),0)
A,B,C=[s.Poly(Qd,Y).nth(j)for j in range(1,4)]
MB=ss*t+(ss*t-2*ss-t*t+t)*Y
BP=H-t*alpha*(Y-1)-A-B*e-C*G
eq(BP,(Y-t)*MB/(2*(2*ss-t)*(t-2)))
dr=ev(I(Qd)/BP,r)
Nr=(r-t)*dr-ev(Qd,r)
eq(Nr,t*t*r*(r-ss)*(r-t)*(r-1)/(2*(t-2)*ev(MB,r)))
coef=s.cancel(ev(F4,r)/Nr)
eq(coef,2*(t-2)*ev(MB,r)/(t*t))
C1=-I(F4)-coef*I(Qd)
C2=I((Y-r)*Qd)
eq(ev(I(Qd),t),0)
eq(ev(C2,t),-t**5/(120*(t-2)))
d=s.symbols('d')
N=(Y-t)*d-Qd
A0=Y**4-F4+coef*N
A1=t*t*d+(Y+t)*Qd-C*Y**4+(r+t)*N
# Original right-hand grade is three scalar powers plus both d coordinates.
for U in (A0,A1):
    assert s.Poly(s.expand(U.subs(d,0)),Y).degree()<=3
eq(Y**4-A0,F4-coef*N)
eq(Y*Y*d-C*Y**4-A1,(Y-r)*N)
for label,dd in [(1,-q(1,2)),(ss,ds),(t,do),(t,D0),(r,dr)]:
    eq(ev(F4-coef*N,label).subs(d,dd),0)
    eq(ev((Y-r)*N,label).subs(d,dd),0)
Mt=ev(MB,r)
g1=s.Poly(2*(t-2)*MB/t**2,Y).nth(1)
eq(ev(C2,t)*C1-ev(C1,t)*C2,t**3*(2*ss-t)*Y**2*(Y-r)*(Y-t)**2/120)
eq(1-t,(-q(1,2))*ev(2*MB/(2*ss-t),1))
eq(ss**2*(ss-t),ds*ev(2*MB/(2*ss-t),ss))
coef0=(2*ss-t)*(t-2)/t**2
eq(g1*C2-C1,coef0*I(Y**2*(Y-t)**2))
print('Original unequal repeated row, paid r, five physical aliases, and live corrected fifth old response: exact')

T,a,k,X=s.symbols('T a k X')
J=(2*T-1)*(66*T**4-132*T**3+84*T*T-18*T+1)/132
evT=lambda P,x:P.subs(T,x)
def integral(p):
    b=s.Poly(p,T).integrate().as_expr()
    return evT(b,1)-evT(b,0)
assert s.Poly(J,T).LC()==1
assert all(integral(T**j*T*(1-T)*J)==0 for j in range(5))
intervals=[(8,9),(26,27),(49,51),(73,74),(91,92)]
assert all(evT(J,q(lo,100))*evT(J,q(hi,100))<0 for lo,hi in intervals)
assert s.resultant(J,evT(J,(1+T)/2),T)==q(314531,1789771561528190828544)
rho=1-a
K=X*(X-rho)*(2*X-rho)
P=2*(1-T)*(a-T)*((1+a)/2-T)
eq(K.subs(X,1-T),P)
def integralX(W):
    v=s.Poly(W,X).integrate().as_expr()
    return v.subs(X,1-T)-v.subs(X,0)
J0=(1-T)**2*(T-a)**2/2
Js=P*P/(3*rho*rho)
eq(integralX(K),J0)
eq(integralX(K*((2*X/rho-1)**2-q(1,3))),Js)
assert evT(J0,(1+a)/2).factor()==(a-1)**4/32
print('Exact K0/shifted K1 primitives, all five real Jacobi roots, no Jacobi midpoint contact')

# An independent exact fixed rational high test of the Laurent-free cardinal correction
# and of the functional projection, not a candidate order-twelve scalar fibre.
rts=list(map(q,['1/10','2/10','3/10','4/10','0','7/10','9/10','41/100','3/5']))
b=rts[2]
mu=q(2,13)
l=q(7,15)
nu=q(-3,14)
weights=[q(j+1,23)for j in range(9)]
L=list(s.Poly(s.prod((T-y)/(x-y)for y in rts if y!=x),T).as_expr()for x in rts)
Bin=[g*(l*int(i==2)+nu*evT(f,mu))for i,(f,g) in enumerate(zip(L,weights,strict=True))]
for j in range(5):
    assert sum(a*x**j/g for a,x,g in zip(Bin,rts,weights,strict=True))==l*b**j+nu*mu**j
F=s.Matrix([b**(j+1)-sum(A*x**(j+1)for A,x in zip(Bin,rts,strict=True))for j in range(5)])
M=s.Matrix([[q(1,i+j+2)-q(1,i+j+3)for i in range(5)]for j in range(5)])
c=M.inv()*F
S=sum(v*T**j for j,v in enumerate(c))
for j in range(5):eq(integral(T**(j+1)*(1-T)*S),F[j])
for jj in range(5):
    H=s.jacobi(jj,1,1,2*T-1)
    eq(integral(T*(1-T)*H**2),q(jj+1,(2*jj+3)*(jj+2)))
print('Exact trace-cardinal identities, independent Riesz Gram solve and all five Jacobi norms')

# Independent exact subset interpolation and degree-eleven subtraction,
# using a signed cardinal rule with a rational symmetric eleven-site nodal.
Z=s.symbols('Z')
pts=list(map(q,['1/10','2/10','3/10','4/10','0','6/10','5/10','7/10','8/10','9/10','1']))
E=s.prod(T-x for x in pts)
off=q(-1,3)
assert integral(E)==0
gg=[integral(s.prod(T-y for y in pts if y!=x))*(x-off)for x in pts]
G0=gg[0]
assert G0!=0
gamma=[g/G0 for g in gg]
plain=T**5+3*T**3-T*T+1
for cnt in (5,6,9):
    Ep=s.prod(T-x for x in pts[:cnt])
    Wp=s.prod(T-x for x in pts[cnt:])
    Qp=s.rem((T-off)*plain,Ep,T)
    Bz=s.div(Ep.subs(T,Z)*Qp-Ep*Qp.subs(T,Z),Z-T,Z)
    assert Bz[1]==0
    I=s.Poly(Wp.subs(T,Z)*Bz[0],Z).integrate().as_expr()
    I=(I.subs(Z,1)-I.subs(Z,0))/G0
    assert s.Poly(I,T).degree()<cnt
    assert all(evT(I,x)==g*evT(plain,x)for x,g in zip(pts[:cnt],gamma[:cnt],strict=True))
    if cnt==6:
        true=sum(g*evT(plain,x)/evT(s.diff(Ep,T),x)for x,g in zip(pts[:cnt],gamma[:cnt],strict=True))
        assert true==integral(Wp*(T-off)*plain)/G0
print('Exact five-, six- and nine-site Bezoutian interpolation, including original sixth integral reduction')
