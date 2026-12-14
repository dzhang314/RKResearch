from itertools import permutations
from math import factorial
import sympy as s

x,g,d,u,Z = s.symbols("x g d u Z")
y = 1-x
K = s.QQ.frac_field(g,d)
mod = s.Poly(x*x-x+s.Rational(1,5),x,domain=K)
q = s.Rational
def R(t):
    n,v = s.fraction(s.cancel(t))
    p = (s.Poly(n,x,domain=K).rem(mod)
         * s.invert(s.Poly(v,x,domain=K),mod)).rem(mod)
    return s.factor(p.as_expr())
def Q(cs):
    """720 Q_e, where cs is the complement list of nonzero clocks."""
    E = s.expand(s.prod(1-c*Z for c in cs))
    return s.expand(sum(q(720,factorial(j))*R(E.coeff(Z,6-j))
                        *s.prod(u+h for h in range(2,j)) for j in range(2,7)))
m = {0:q(1,12),x:q(5,12),y:q(5,12),1:q(1,12)}
def pairs(a,b):
    """The two singleton clocks a,b."""
    N = lambda t:(2*t-1)*(2*t*t-2*t+q(1,5))
    L = lambda t:-(m[a]*N(a))**2*(t-b)/(a-b)-(m[b]*N(b))**2*(t-a)/(b-a)
    return {(c,e):R((m[c]*m[e]+(L(c)+L(e))/(2*N(c)*N(e)))/(2 if c==e else 1))
            for c in m for e in m}
def num(t): return s.fraction(R(t))[0]
def res(a,b,symbol): return R(s.resultant(num(a),num(b),symbol))
def nonzero(t): assert R(t) != 0

# Terminal clock 1, with other double at 0 or x.
W = pairs(x,y); assert W[0,0] == -q(1,72)
W = pairs(0,y)
B = R(W[0,x]/m[x])
assert R(B-(1-2*x)/3) == 0
nonzero(B-x)
for a in (1,y): nonzero(B-x*x/a)
Ay=R((W[x,y]-W[x,x]*(x-y)*(x-1)/((y-x)*(y-1)))/m[x])
A1=R(x-B-Ay)
assert Ay==1
assert R(B/x+Ay/(x-y)+A1/(x-1)+1-4*(5*x-1)/3)==0

# Terminal clock 0 with a clock 1 anywhere: check the singleton tail and
# the fixed nonzero double at the penultimate stage by omitted-vertex sums.
assert R(Q([x,x,1]).subs(u,-y/x)-(9-20*x)) == 0
assert R(Q([1,1,y]).subs(u,-x/y)-(50*x-23)) == 0
rootset=(1,-1,-2)
nr = 0
for c,s1,s2,singletons in ((x,y,1,(y,1)),(1,x,y,(x,y))):
    W=pairs(*singletons)
    for a,b,e in permutations((c,s1,s2)):
        if c==1 and [t for t in (a,b,e) if t!=1] == [y,x]: continue
        i=(a,b,e).index(c)+2
        for lam in rootset:
            k=R(-s.sympify(c)/lam)
            eta,nu=[t for t in rootset if t!=lam]
            for ep in ([eta,nu] if i==3 else [eta]):
                if i==2:
                    G=g; H=R(W[b,e]/m[e])
                    V=R(1/(720*k*H*G*a))
                    J=R((W[c,e]-V)/m[e]); F=R(W[c,b]-m[b]*G)
                    B4=R(m[e]*(1-e))
                if i==3:
                    G=R(-c*(c-a)/(a*ep)); H=g
                    J=R(W[a,e]/m[e]); V=R(1/(720*k*H*G*a))
                    F=W[c,c]; B4=R(m[e]*(1-e))
                if i==4:
                    G=R(W[a,b]/m[b]); V=W[c,c]
                    H=R(1/(720*k*V*G*a))
                    J=R((-q(1,eta)-q(1,nu)-H*b/(c*(c-b)))*c*(c-a)/a)
                    F=R(W[c,b]-m[c]*H); B4=R(m[c]*(1-c))
                S2=R((b-G)/(G*a)); S3=R(J/(H*G))
                S4=R(F/(V*H)); S5=R((B4-V)/(k*V))
                A=R(1/a+S2+S3+S4+S5+1/k-6)
                C=R(a*S2+b*S3+e*S4+c*S5-(6*c-3))
                if i==2: nonzero(res(A,C,g))
                if i==3: nonzero(res(A,V-(W[c,e]-m[e]*H),g))
                if i==4: nonzero(A)
                nr+=1
assert nr==36

# Terminal inner clock x. Penultimate singleton y is excluded by its
# prescribed tail root, and the other double d has the same residual cubic.
assert R(Q([x,x,1]).subs(u,(x-y)/x)+1)==0
assert R(Q([x,x,1,1]).subs(u,(x-y)/x)-(23-30*x))==0
for cs, cubic in [
    ([1,1,x,y], (u-2)*(u-1)**2),
    ([x,y,1],   (u-1)*(u+1)*(u+2)),
    ([x,x,y,1], (u-1)*(u*u+(3-6*x)*u+2)),
]:
    assert s.expand(Q(cs)-u*cubic)==0
for h,singletons in [(0,(y,1)),(1,(0,y)),(y,(0,1))]:
    W=pairs(*singletons)
    nonzero(W[x,x]-m[x]*(1-x))

# Terminal inner x, penultimate nonzero double h.
nr=0
for h,z in ((1,y),(y,1)):
    W=pairs(0,z)
    for a,b,e in permutations((x,h,z)):
        cs=[0,a,b,e]; j=cs.index(h); i=cs.index(x); l=cs.index(z)
        if j==2: continue  # Irreducible quadratic cannot split 1+1.
        L1=m[0]
        L2=R((q(1,6)-b*(q(1,2)-L1))/(a-b))
        L3=R(q(1,2)-L1-L2)
        H=R(L3/m[e]); J=R((L2-m[b]*g)/m[e])
        U=s.Matrix([[0,0,0,0],[a,0,0,0],[b-g,g,0,0],[e-J-H,J,H,0]])
        Vx=R(W[h,x]-m[h]*(1-h)+W[h,h]+m[z]*U[l,j]-m[h]*U[j,i])
        Vz=R(W[h,z]-m[h]*U[j,l]-m[z]*U[l,j])
        D=R(x*Vx+h*W[h,h]+z*Vz)
        P=R(L3*g*a-(q(1,8)-L2*a*a-L3*b*b+(h-x)*D))
        coeff=R(s.diff(P,g)); const=R(P.subs(g,0))
        if coeff==0: nonzero(const)
        else:
            G=R(-const/coeff); J0=R(J.subs(g,G))
            if j==3:
                nonzero((h-J0-H)/h+J0/(h-a)+H/(h-b)-(5-6*x)/2)
            else:
                M54=R(1/(720*(x-h)*H*G*h))
                F=W[h,z]-m[z]*J0 if e==z else W[h,x]-m[h]*(1-h)+W[h,h]+m[z]*G
                nonzero(M54-F)
        nr+=1
assert nr==8

# Terminal inner x, penultimate origin. d stands for b5 q5.
W=pairs(y,1)
for a,b,e in permutations((x,y,1)):
    cs=[0,a,b,e]; i=cs.index(x); j=cs.index(y); l=cs.index(1)
    L1=R(m[0]+2*d/(x-1))
    L2=R((q(1,6)-b*(q(1,2)-L1))/(a-b))
    L3=R(q(1,2)-L1-L2)
    H=R(L3/m[e]); J=R((L2-m[b]*g)/m[e])
    U=[0,a,b-g,R(e-J-H)]
    V={x:R(W[0,x]-m[0]+W[0,0]+m[y]*U[j]+m[1]*U[l]),
       y:R(W[0,y]-m[y]*U[j]),1:R(W[0,1]-m[1]*U[l])}
    P=R(x*V[x]+y*V[y]+V[1]-d)
    E=R(L3*g*a-(q(1,8)-L2*a*a-L3*b*b-x*d))
    Tall=R(x*V[e]*H*g*a-q(1,720))
    G=R(-P.subs(g,0)/s.diff(P,g))
    nonzero(res(E.subs(g,G),Tall.subs(g,G),d))
print("All Lobatto clock-set exclusions reproduced.")
