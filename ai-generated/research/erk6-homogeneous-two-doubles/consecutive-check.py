from math import factorial
import sympy as s
x,z=s.symbols("x z")
D=10*x*x-12*x+3
S=(12*x*x-15*x+4)/D
T=(15*x*x-20*x+6)/(5*D)
D4=50*x**4-120*x**3+105*x*x-40*x+6
M3=60*x**3-116*x*x+66*x-9
P8=17100*x**8-84840*x**7+181000*x**6-216972*x**5+160002*x**4-74424*x**3+21348*x*x-3456*x+243
sig=x+S
J=lambda a:s.Rational(1,4)-(sig-a)/3+(6*(sig-1)/5-sig*a+a*a)/2
J0=(3-2*sig)/60
Nx=x*(x*x-S*x+T)
Zlin=s.rem(J(z)**2,z*z-S*z+T,z)
Wxx=(J(x)**2-Zlin.subs(z,x))/(2*Nx*Nx)
assert s.cancel(Wxx-(1-x)*J(x)/Nx+M3/(72*x*x*D4))==0
F=z*(J(x)**2-J0**2-2*(1-x)*J(x)*Nx)+x*(J0**2-J(z)**2)
C=5*D*z*z-5*(12*x*x-15*x+4)*z+(15*x*x-20*x+6)
Rn=s.resultant(s.cancel(900*D*D*F),C,z)
assert s.expand(Rn-625*x*x*D**3*(15*x*x-20*x+6)*D4*P8)==0

def field(P,p):
    mod=s.Poly(P,x,modulus=p)
    assert mod.degree()==s.degree(P,x) and mod.is_irreducible
    class K:
        def __init__(self,a=0):
            self.t=(a if type(a)==s.Poly else s.Poly(a,x,modulus=p)).rem(mod)
        @staticmethod
        def cv(a):return a if type(a)==K else K(a)
        def __bool__(a):return not a.t.is_zero
        def __add__(a,b):
            if type(b) not in (K,int):return NotImplemented
            return K(a.t+K.cv(b).t)
        __radd__=__add__
        def __neg__(a):return K(-a.t)
        def __sub__(a,b):
            if type(b) not in (K,int):return NotImplemented
            return a+-K.cv(b)
        def __rsub__(a,b):return K.cv(b)+-a
        def __mul__(a,b):
            if type(b) not in (K,int):return NotImplemented
            return K(a.t*K.cv(b).t)
        __rmul__=__mul__
        def inv(a):
            assert a
            return K(s.invert(a.t,mod))
        def __truediv__(a,b):return a*K.cv(b).inv()
        def __rtruediv__(a,b):return K.cv(b)*a.inv()
        def __pow__(a,n):
            r=K(1)
            for _ in range(n):r=r*a
            return r
        def out(a):return tuple(int(a.t.nth(i))%p for i in range(mod.degree()))
    return K

def quadratic(K,S,T):
    class E:
        def __init__(self,a=0,b=0):self.a,self.b=K.cv(a),K.cv(b)
        @staticmethod
        def cv(a):return a if type(a)==E else E(a)
        def __bool__(a):return bool(a.a) or bool(a.b)
        def __add__(a,b):
            b=E.cv(b);return E(a.a+b.a,a.b+b.b)
        __radd__=__add__
        def __neg__(a):return E(-a.a,-a.b)
        def __sub__(a,b):return a+-E.cv(b)
        def __rsub__(a,b):return E.cv(b)+-a
        def __mul__(a,b):
            b=E.cv(b)
            return E(a.a*b.a-T*a.b*b.b,a.a*b.b+a.b*b.a+S*a.b*b.b)
        __rmul__=__mul__
        def norm(a):return a.a*a.a+S*a.a*a.b+T*a.b*a.b
        def inv(a):
            n=a.norm()
            return E((a.a+S*a.b)/n,-a.b/n)
        def __truediv__(a,b):return a*E.cv(b).inv()
        def __rtruediv__(a,b):return E.cv(b)*a.inv()
        def __pow__(a,n):
            r=E(1)
            for _ in range(n):r=r*a
            return r
    return E

def nodes(K):
    X=K(x); A=10*X*X-12*X+3
    return X,(12*X*X-15*X+4)/A,(15*X*X-20*X+6)/(5*A)
def pair_data(X,Y,Z):
    sig=X+Y+Z
    J=lambda a:1/(4+0*X)-(sig-a)/3+(6*(sig-1)/5-sig*a+a*a)/2
    J0=(3-2*sig)/60
    a=[0,X,Y,Z]
    n=[-X*Y*Z, X*(X-Y)*(X-Z),Y*(Y-X)*(Y-Z),Z*(Z-X)*(Z-Y)]
    j=[J0,J(X),J(Y),J(Z)]
    m=[j0/d0 for j0,d0 in zip(j,n)]
    def W(i,h,s1,s2):
        def L(t):
            return -(j[s1]**2)*(t-a[s2])/(a[s1]-a[s2])-(j[s2]**2)*(t-a[s1])/(a[s2]-a[s1])
        return (m[i]*m[h]+(L(a[i])+L(a[h]))/(2*n[i]*n[h]))/(2 if i==h else 1)
    return m,W

def polynomial(F,cs):
    def mult(a,b):
        arr=[F(0)]*(len(a)+len(b)-1)
        for i,u in enumerate(a):
            for j,v in enumerate(b):arr[i+j]=arr[i+j]+u*v
        return arr
    E=[F(1)]
    for c in cs:E=mult(E,[F(1),-c])
    Q=[F(0)]*5
    for j in range(2,7):
        a=[F(720)/factorial(j)*E[6-j]]
        for h in range(2,j):a=mult(a,[F(h),F(1)])
        for i,w in enumerate(a):Q[i]=Q[i]+w
    assert not Q[0] and Q[1]
    return Q[1:]
def value(F,f,u):return sum((v*u**j for j,v in enumerate(f)),F(0))

K=field(M3,13)
X,S,T=nodes(K); E=quadratic(K,S,T)
X,Y,Z=E(X),E(0,1),E(S,-1)
m,W=pair_data(X,Y,Z)
A=m[3]*(1-Z)-W(1,3,2,3)
G=W(2,3,2,3)/m[3]
f=polynomial(E,[X,X,Y,Z])
lam=-f[0]/(720*X*X*A*G*Y)
assert A.norm().out()==(3,6,12)
assert value(E,f,lam).norm().out()==(4,11,0)

K=field(P8,7)
X,S,T=nodes(K); E=quadratic(K,S,T)
Y,Z=E(S,-1),E(0,1); XX=E(X); sig=XX+Y+Z
J=lambda a:E(1)/4-(sig-a)/3+(6*(sig-1)/5-sig*a+a*a)/2
J0=(3-2*sig)/60; Jx=J(XX); Nx=XX*(XX-Y)*(XX-Z)
f=Z*(Jx*Jx-J0*J0-2*(1-XX)*Jx*Nx)+XX*(J0*J0-J(Z)**2)
Z=-f.a/f.b; Y=S-Z
assert not (Z*Z-S*Z+T)
m,W=pair_data(X,Y,Z)
A=m[3]*(1-Z)-W(1,3,0,3)
G=Z-W(0,3,0,3)/m[3]
f=polynomial(K,[X,X,Y,Z])
lam=-f[0]/(720*(Y-X)**2*A*G*Y)
assert (W(0,3,0,3)-m[3]*Z).out()==(6,0,5,1,6,6,0,2)
assert A.out()==(1,1,3,3,1,2,4,5)
assert value(K,f,lam).out()==(4,1,6,3,2,2,1,6)
print("Both consecutive terminal repeat exclusions reproduced.")
