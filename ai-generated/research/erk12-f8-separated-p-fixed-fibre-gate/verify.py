"""Exact normalized p=1,t=2,s=3,r next scalar fibre."""
import sympy as S
from sympy import QQ
Y,r,u=S.symbols("Y r u")
Q=S.Rational;t=Q(2);s=Q(3);p=Q(1);T=Q(10);nu=Q(408,253);z=Q(27,11)
I=lambda f,x:S.cancel(sum(c*x**(j+1)/(j+1)for (j,),c in S.Poly(f,Y).terms()))
meta=[0,T,p,t,s,r]
P=S.prod(Y-w for w in meta)
Pj=[S.cancel(P/(Y-w))for w in meta]
B0=Y*(Y-p)*(Y-t)*(Y-s)
B1=S.interpolate([(0,0),(p,1),(t,nu),(s,z)],Y)
ell=lambda v:[S.prod((v-j)/(i-j)for j in (p,t,s)if j!=i)for i in (p,t,s)]
def construct(j):
    return [I(P*Y**j,T),I(P*Y**(j+1),T),z*I(Pj[4]*Y**j,T)+I(Pj[2]*Y**j,T)-2*nu*I(Pj[3]*Y**j,T)]+[I(Pj[5]*Y**j,T)*I(B,r)-sum(e*I(Pj[k+2]*Y**j,T)*I(B,w)for k,(e,w) in enumerate(zip(ell(r),(p,t,s))))for B in (B0,B1)]
M=S.Matrix([construct(j)for j in range(5)]).T
f=6465424*r**3-8159204*r**2-28134375*r-17763750
assert S.factor(M.det(method="domain-ge"))== -125000000000000000000000000000*(r-3)**2*(r-2)**2*(r-1)**2*f/7686509352387327
K=QQ.alg_field_from_poly(S.Poly(f,r));rr=K.unit
def co(v):return K.new([QQ.convert(a)for a in S.Poly(S.rem(v,f,r),r).all_coeffs()])
A=[[co(v)for v in row]for row in M.tolist()]
for j in range(4):
    v=next(i for i in range(j,5)if A[i][j]!=K.zero)
    A[j],A[v]=A[v],A[j]
    q0=A[j][j];A[j]=[v/q0 for v in A[j]]
    for i in range(5):
        if i!=j:
            coeff=A[i][j]
            A[i]=[a-coeff*b for a,b in zip(A[i],A[j])]
assert all(a==K.zero for a in A[-1])
C=[-A[j][-1]for j in range(4)]+[K.one]
U=K.poly_ring(u); V=K.poly_ring(Y)
toU=lambda cs:U.new({(j,):a for j,a in enumerate(cs)})
toV=lambda cs:V.new({(j,):a for j,a in enumerate(cs)})
uv=U.gens[0];yv=V.gens[0]
Q4=toU(C)
F10=toV(C)
for v in (K.zero,K.convert(T),K.one,K.convert(t),K.convert(s),rr):
    F10*=yv-v
T0=K.convert(T)
def er(g,a):return sum((c*a**j[0] for j,c in g.items()),K.zero)
def primitive(g,a):return sum((c*a**(j[0]+1)/(j[0]+1)for j,c in g.items()),K.zero)
assert primitive(F10,T0)==primitive(yv*F10,T0)==K.zero
def gi(v):
    g0,rem=V.div(F10,yv-v)
    assert rem==V.zero
    return primitive(g0,T0)
gp,gt,gs,gr=map(gi,(K.one,K.convert(t),K.convert(s),rr))
assert all(v!=K.zero for v in (gp,gt,gs,gr))
zr=(gp*(K.convert(t)-rr)+K.convert(nu)*gt*(rr-K.one))/(gr*K.convert(t-p))
assert zr!=K.zero
B0v=V.new({mon:K.convert(coef)for mon,coef in S.Poly(B0,Y).terms()})
B1v=V.new({mon:K.convert(coef)for mon,coef in S.Poly(B1,Y).terms()})
r0=er(B0v,rr);assert r0!=K.zero
W=B0v*(zr-er(B1v,rr))+B1v*r0
assert er(W,rr)==zr*er(W,K.one)
assert er(W,K.convert(t))==K.convert(nu)*er(W,K.one)
assert er(W,K.convert(s))==K.convert(z)*er(W,K.one)
# True cardinal integral at every prospective scalar root u:
# integral of (F10(Y)-F10(u))/(Y-u) as a polynomial in u.
gu=U.zero
for (j,),c in F10.items():
    for i in range(j):gu+=c*T0**(j-i)/(j-i)*uv**i
lf=U.zero
for i,w in enumerate((p,t,s)):
    h=U.one
    for j in (p,t,s):
        if j!=w:h=h*(uv-K.convert(j))/K.convert(w-j)
    lf+=h*[gp,gt,gs][i]*primitive(W,K.convert(w))
iw=U.new({(j+1,):a/(j+1)for (j,),a in W.items()})
E=U.rem(gu*iw-lf,Q4)
assert E!=U.zero
print("p=1,t=2,s=3,tau=10: exact r determinant degree 3 after all live distinct factors; unique quartic completion")
print("actual next single-innovation read on W",E.degree(),"gcd with actual free four-node factor",U.gcd(E,Q4).degree())
print("exact cardinal guards",S.Poly(f,r).intervals(eps=Q(1,10**14)))
assert U.gcd(E,Q4).degree()==0
assert S.factor_list(f,r)[1]==[(f,1)]
from fractions import Fraction
def point(z):
    v=Fraction(int(z.numerator),int(z.denominator));return v,v
def times(I,J):
    u=[a*b for a in I for b in J];return min(u),max(u)
def plus(I,J):
    return I[0]+J[0],I[1]+J[1]
def at_poly(C,J):
    a=point(0)
    for c in C:a=plus(times(a,J),c)
    return a
R0=S.Poly(f,r).intervals(eps=Q(1,10**70))
assert len(R0)==1 and R0[0][1]==1
i0=tuple(Fraction(a)for a in R0[0][0])
assert Fraction("3.01054295")<i0[0]<i0[1]<Fraction("3.01054297")
def atK(v):
    return at_poly([point(u)for u in v.to_list()],i0)
def pst(F,degree,iv):
    return at_poly([atK(F.get((j,),K.zero))for j in range(degree,-1,-1)],iv)
BB=[tuple(map(Fraction,a))for a in [
    ("1.90338207","1.90338208"),("4.63068754","4.63068756"),
    ("7.23370145","7.23370146"),("9.12039579","9.12039580")]]
for J in BB:
    l,h=pst(Q4,4,point(J[0])),pst(Q4,4,point(J[1]))
    assert l[0]>0>h[1] or l[1]<0<h[0]
TQ=U.new({k:v for k,v in F10.items()})
assert U.gcd(TQ,gu).degree()==0
dTQ=U.new({(j-1,):j*c for (j,),c in TQ.items() if j})
assert U.gcd(TQ,dTQ).degree()==0
def sgn(I):
    assert I[0]*I[1]>0
    return 1 if I[0]>0 else -1
allboxes=[point(0),point(1),BB[0],point(2),point(3),i0,*BB[1:],point(10)]
assert all(a[1]<b[0]for a,b in zip(allboxes,allboxes[1:]))
signs=[sgn(pst(gu,9,J))*sgn(pst(dTQ,9,J)) for J in allboxes]
print("all four actual free scalar roots are real and simple separated; all ten physical cardinal masses live with signs",signs)
