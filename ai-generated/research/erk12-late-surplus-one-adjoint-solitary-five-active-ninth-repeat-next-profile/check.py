"""Exact true ninth-repeat row calibration, post-repeat two linear identities, and marker."""
from itertools import permutations
import sympy as s
from flint import nmod_poly as Mod
X,Y,v,k=s.symbols("X Y v k")
D=3*Y**2-15*Y+20
x=Y*(Y-2)*(2*Y-5)/D
B=X**2*(X-2)**2/4;H=s.integrate(B,X);J=5*H/4;P=X**2*(X-2)/4
K0=-X**2*(6*X**2-23*X+21)/12
Q=X*(X-1)*(X-2)*(X-x);IQ=s.integrate(Q,X)
C=6*Y**4-60*Y**3+225*Y**2-360*Y+200
simp=lambda t:s.factor(s.cancel(t))
ell=simp(IQ.subs(X,Y)/Q.subs(X,Y))
U=simp(s.integrate(H,X).subs(X,Y)/ell)
uy=simp(B.subs(X,Y)-U/(Y-x));dy=simp(uy-B.subs(X,Y))
vy=simp(uy/(Y-2));ky=simp(J.subs(X,Y)-5*U/4)
assert s.cancel(U-Y**3*(Y-2)*(Y-1)*(Y**2-6*Y+10)**2/(2*C))==0
assert s.cancel(vy+Y**3*(Y**2-10*Y+20)/(4*C))==0
u=(X-2)*v;chi=k-(X+7)*u/4
def mom(f):
    p=s.Poly(f,X);t=p.nth
    assert p.degree()<=4 and t(0)==0
    return s.integrate(f,X)+(2*t(1)+s.Rational(4,3)*t(2)+(2-X)*t(3))*v+s.Rational(4,5)*t(4)*(chi-(s.Rational(4,3)+X**2-2)*v)
Fs=[K0,s.cancel(X*B-X*Q/4),s.cancel(X**5-X*Q)]
out=[mom(f)+g for f,g in zip(Fs,[v,-2*v/3,-X**6/6+8*v])]
def sub(z,uu,kk):return {X:z,v:uu,k:kk}
def interp(q1,qx,qy):
    return simp(q1*(X-x)*(X-Y)/((1-x)*(1-Y))+qx*(X-1)*(X-Y)/((x-1)*(x-Y))+qy*(X-1)*(X-x)/((Y-1)*(Y-x)))
rows=[]
for j,o in enumerate(out):
    assert s.cancel(s.diff(o,v).subs(X,2))==0
    de=simp(o.subs(sub(2,0,J.subs(X,2)),simultaneous=True)/J.subs(X,2))
    dx=simp(o.subs(sub(x,0,J.subs(X,x)),simultaneous=True)/J.subs(X,x))
    d=simp(de+(X-2)*(dx-de)/(x-2))
    qx=simp(s.diff(o,v).subs(X,x)/(x-2))
    o1=simp(o.subs(sub(1,P.subs(X,1),J.subs(X,1)),simultaneous=True))
    q1=simp((o1-d.subs(X,1)*J.subs(X,1))/B.subs(X,1))
    oy=simp(o.subs(sub(Y,vy,ky),simultaneous=True)+[U*(x+7)/4,-x*U,0][j])
    qy=simp((oy-d.subs(X,Y)*ky)/uy)
    rows.append((interp(q1,qx,qy),d))
def read(j):
    a,d=rows[j]
    return a*u+d*k
M=(X-Y)*Q
F1=s.cancel(X*B-M/4);F2=s.cancel(X**5-M)
def linear(f):return [simp(s.diff(f,v)),simp(s.diff(f,k)),simp(f.subs({v:0,k:0}))]
E2=linear(read(2)-mom(F2)+X**6/6-8*v)
AA=s.Rational(4,5)*(k-J)
Eu=read(1)+2*v/3-mom(F1)
Dy=simp((Eu-x*AA)/(Y-x));Gx=AA-Dy
Ly=mom(Q/Q.subs(X,Y))
Gn=simp(dy*B.subs(X,Y)/uy*(Ly+Dy/B.subs(X,Y)));Gt=Dy-Gn
E0=linear(read(0)-v-mom(K0)+(x+7)*Gx/4-(4*Y-5*x-7)*Gn/4-K0.subs(X,Y)*Gt/B.subs(X,Y))
D6=s.Poly(s.cancel(D**2*(3*x**2-15*x+20)),Y).as_expr()
guard=Y*(Y-1)*(Y-2)*(2*Y-5)*D*C*(Y**2-10*Y+20)*(Y**2-6*Y+10)*D6
guard*=simp(x-1).as_numer_denom()[0]*simp(x-2).as_numer_denom()[0]
gp=s.Poly(guard,Y,domain=s.QQ).sqf_part()
for f in E0+E2+[t for pair in rows for t in pair]:
    d=s.Poly(f.as_numer_denom()[1],Y,domain=s.QQ).sqf_part()
    assert d.gcd(gp).degree()==d.degree()
for z,expected in [(2,-4*(Y-2)**3/D),(x,-8*Y*(Y**2-6*Y+10)**3*(2*Y**2-9*Y+12)/(D*D6))]:
    assert s.cancel(E2[0].subs(X,z))==0
    assert s.cancel((E2[1]*J+E2[2]).subs(X,z))==0
    assert s.cancel(E2[1].subs(X,z)-expected)==0
    # On a dirty peer, subtract stage two; just the coefficient on its mark remains.
    assert s.cancel((rows[2][1]-s.Rational(4,5)*s.Poly(F2,X).nth(4)).subs(X,z)-expected)==0
for f in [D,Y**2-6*Y+10,2*Y**2-9*Y+12]:assert s.discriminant(f,Y)<0
print("Exact original ninth-repeat amplitudes and three sixth-grade fitted rows; guarded affine post-repeat equations E0,E2 force unchanged k at either exception, or zero dirty mark.")
truepol=[]
for E in (E0,E2):
    num=s.factor(E[2]).as_numer_denom()[0]
    truepol.append(s.Poly(s.cancel(num/(X**2*(X-Y)**2)),X,Y,domain=s.ZZ))
assert [max(i+j for (i,j),c in f.terms()) for f in truepol]==[10,4]
row0=[[simp(f.subs(X,0)) for f in E[:2]] for E in (E0,E2)]
assert all(s.cancel(E[2].subs(X,0))==0 for E in (E0,E2))
det=simp(s.det(s.Matrix(row0)))
p18=s.Poly(s.cancel(det.as_numer_denom()[0]/(Y*(2*Y-5))),Y,domain=s.ZZ)
assert p18.degree()==18 and p18.LC()==288 and p18.primitive()[0]==1
for p in (1321,10000019):
    assert s.isprime(p)
    xx=Mod([0,1],p);one=Mod([1],p);zero=Mod([0],p);iv=lambda n:pow(int(n)%p,-1,p)
    fixed=132*xx**5-330*xx**4+300*xx**3-120*xx**2+20*xx-1
    nodes=[int(a) for a,m in fixed.roots() if m==1]
    assert fixed.degree()==5 and len(set(nodes))==5 and 0 not in nodes and 1 not in nodes
    def evalpoly(f,r):
        z=zero
        for (i,j),c in f.terms():
            z+=int(c)*pow(r,i,p)*xx**(i+j)
        return z
    for w,t in permutations(nodes,2):
        r=t*iv(w)%p
        fa,fb=[evalpoly(f,r) for f in truepol]
        assert (fa.degree(),fb.degree())==(10,4) and fa.gcd(fb).degree()==0
    print(f"{p}: all 20 ordered distinct interior pairs preserve degrees 10,4 and have coprime truthful-stage polynomials.")
    def py(f):return Mod([int(s.numer(c))*iv(s.denom(c)) for c in s.Poly(f,Y).all_coeffs()[::-1]],p)
    f=py(p18.as_expr());assert f.degree()==18
    def qiv(a):
        if not isinstance(a,Mod):a=int(a)*one
        g,b,_=a.xgcd(f)
        assert g==one and (b*a)%f==one
        return b%f
    def rat(g):
        a,b=s.cancel(g).as_numer_denom()
        return py(a)*qiv(py(b))%f
    zx=rat(x);uy0=rat(uy);ky0=rat(ky)
    rrows=[[rat(t) for t in row] for row in row0]
    JJ=lambda t:(t**3*(3*t*t-15*t+20)*iv(48))%f
    ratio=qiv(xx)
    def mark(t):return (t*(132*t**5-330*t**4+300*t**3-120*t*t+20*t-1))%f
    for w in nodes:
        s0=w*ratio%f
        de=mark(2*s0)*qiv(JJ(2*one))%f
        dx=mark(zx*s0%f)*qiv(JJ(zx))%f
        slope=(dx-de)*qiv(zx-2)%f
        dm=lambda t:(de+(t-2)*slope)%f
        q1=(mark(s0)-JJ(one)*dm(one))*4%f
        qy=-ky0*dm(xx)*qiv(uy0)%f
        q0=(q1*zx*xx*qiv((one-zx)*(one-xx)%f)+qy*zx*qiv((xx-one)*(xx-zx)%f))%f
        marker=[-2*q0%f,dm(zero)]
        g=f
        for row in rrows:g=g.gcd((row[0]*marker[1]-row[1]*marker[0])%f)
        assert g.degree()==0
    print(f"{p}: degree-18 changed-origin candidate quotient, all 5 fixed interior w choices give full rank after the terminal marker.")
print("Truthful ninth-stage repeat y!=0 forces a new nontruthful clean nonzero fifth label at original stage 10.")
