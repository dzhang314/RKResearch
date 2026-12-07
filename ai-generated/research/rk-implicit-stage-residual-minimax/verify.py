#!/usr/bin/env python3
"""Exact algebraic replay of implicit-residual-output theorem examples.

Requires SymPy. All assertions use rational or exact quadratic arithmetic;
display-only approximations are explicitly marked.
"""
from functools import lru_cache
from itertools import product
import sympy as S

Q=S.Rational
M=S.Matrix
x,y,z,t,w,R=S.symbols('x y z t w R', real=True)
I=S.I
sqrt=S.sqrt

def zero(a):
    return S.simplify(a)==0

def check(a,b=0):
    assert zero(a-b),(a,b)

def matcheck(A,B):
    assert A.shape==B.shape
    for a,b in zip(A,B): check(a,b)

# Exact labeled examples and independently enumerated rooted trees.
@lru_cache(None)
def trees(n):
    if n==1: return ((),)
    children=[(k,t) for k in range(1,n) for t in trees(k)]
    out=[]
    def recurse(rem,j,cs):
        if not rem:
            out.append(tuple(cs)); return
        for i in range(j,len(children)):
            k,t=children[i]
            if k>rem: break
            recurse(rem-k,i,cs+[t])
    recurse(n-1,0,[])
    return tuple(out)

@lru_cache(None)
def size(t): return 1+sum(size(u) for u in t)

@lru_cache(None)
def factorial(t): return size(t)*S.prod(factorial(u) for u in t)

def phi(A,t):
    v=S.ones(A.rows,1)
    for u in t: v=v.multiply_elementwise(A*phi(A,u))
    return v.applyfunc(S.simplify)

g=1-1/sqrt(2)
methods={
    'Euler': (M([[1]]),M([1]),1),
    'midpoint': (M([[Q(1,2)]]),M([1]),2),
    'RadauIIA2': (M([[Q(5,12),-Q(1,12)],[Q(3,4),Q(1,4)]]),M([Q(3,4),Q(1,4)]),3),
    'Gauss2': (M([[Q(1,4),Q(1,4)-sqrt(3)/6],
                   [Q(1,4)+sqrt(3)/6,Q(1,4)]]),M([Q(1,2),Q(1,2)]),4),
    'LobattoIIIC2': (M([[Q(1,2),-Q(1,2)],[Q(1,2),Q(1,2)]]),M([Q(1,2),Q(1,2)]),2),
    # This SDIRK is not asserted algebraically stable.
    'SDIRK2': (M([[g,0],[1-g,g]]),M([1-g,g]),2),
}
order_count=0
for name,(A,b,p) in methods.items():
    s=A.rows
    B=S.diag(*b)
    ell=(b.T*A.inv()).applyfunc(S.simplify)
    for n in range(1,p+1):
        for T in trees(n):
            check((b.T*phi(A,T))[0],1/factorial(T));order_count+=1
    assert any(not zero((b.T*phi(A,T))[0]-1/factorial(T)) for T in trees(p+1))
    Res=(S.eye(s)-z*A).inv()
    P=(ell*Res).applyfunc(S.simplify)
    Qrow=(z*b.T*Res).applyfunc(S.simplify)
    matcheck(P,Qrow+ell)
    matcheck(ell*A,b.T)
    # Direct weighted/stage output identity, for arbitrary slope and residual.
    kv=M(S.symbols('k:'+str(s)))
    rv=M(S.symbols('r:'+str(s)))
    h,Y0=S.symbols('h Y0')
    Y=Y0*S.ones(s,1)+h*A*kv+rv
    check((1-(ell*S.ones(s,1))[0])*Y0+(ell*Y)[0]
          -(Y0+h*(b.T*kv)[0]),(ell*rv)[0])
    if name!='SDIRK2':
        G=B*A+A.T*B-b*b.T
        for i in range(1,s+1):
            from itertools import combinations
            for inds in combinations(range(s),i):
                assert S.simplify(G.extract(inds,inds).det())>=0
    Rin=S.simplify(1-sum(ell))
    q=(p-1)//2
    E=[S.factorial(j)*A**j*S.ones(s,1) for j in range(q+1)]
    for i,j in product(range(q+1),repeat=2):
        check((E[i].T*B*E[j])[0],Q(1,i+j+1))
    norm2=S.simplify((ell*B.inv()*ell.T)[0])
    low=(q+1)**2*(1+Rin**2)-2*Rin*(-1)**q*(q+1)
    assert S.simplify(norm2-low)>=0
    if p%2==0:
        k=q+1
        e=S.factorial(k)*A**k*S.ones(s,1)
        rstar=S.simplify((2*q+3)*(e.T*B*e)[0]-1)
        C=S.binomial(2*q+2,q+1)
        den=S.simplify(1+C**2*rstar)
        num=S.simplify(1-Rin*(-1)**(q+1))
        if num:
            assert den>0
            strong=low+(2*q+3)*num**2/den
            assert S.simplify(norm2-strong)>=0
        if name=='LobattoIIIC2':
            check(rstar,Q(1,2));check(norm2,strong);check(norm2,2)
    print(name,'p',p,'Rinf',Rin,'dual norm squared',norm2)
print('paid ordinary tree conditions',order_count)

# Legendre endpoint formula, including the even-grade polynomial residual.
for q in range(13):
    H=M(q+1,q+1,lambda i,j:Q(1,i+j+1))
    row=M([[1-R]+[1]*q])
    check((row*H.inv()*row.T)[0],
          (q+1)**2*(1+R**2)-2*R*(-1)**q*(q+1))
    n=q+1
    L=S.diff(x**n*(x-1)**n,x,n)/S.factorial(n)
    L=S.Poly(L,x)
    C=S.binomial(2*n,n)
    check(L.LC(),C)
    check(L.eval(0),(-1)**n);check(L.eval(1),1)
    for j in range(n):check(S.integrate(L.as_expr()*x**j,(x,0,1)))
    check(S.integrate(L.as_expr()**2,(x,0,1)),Q(1,2*n+1))
    a=H.inv()*M([Q(1,n+j+1) for j in range(n)])
    residual=x**n-sum(a[j]*x**j for j in range(n))
    check(residual,L.as_expr()/C)
print('endpoint Gram and even extension: q=0..12')

# Polynomial quotient realization of collocation.  This does not need the roots.
for s in range(1,13):
    for name in ('Gauss','right-Radau'):
        p=2*s if name=='Gauss' else 2*s-1
        L=S.legendre(s,2*x-1)
        pi=S.Poly(L if name=='Gauss' else L-S.legendre(s-1,2*x-1),x).monic()
        assert pi.eval(0)!=0
        A=M(s,s,lambda i,j:S.rem(S.Poly(x**(j+1)/S.Integer(j+1),x),pi).nth(i))
        b=M([Q(1,j+1) for j in range(s)])
        ell=(b.T*A.inv()).applyfunc(S.cancel)
        Rin=pi.eval(1)/pi.eval(0)
        matcheck(ell,M([[1-Rin]+[1]*(s-1)]))
        # In quotient coordinates, quadrature of a polynomial means integrate
        # its remainder. Gaussian/right-Radau exactness is checked explicitly.
        for k in range(p):
            v=S.rem(S.Poly(x**k,x),pi)
            check(sum(v.nth(i)/S.Integer(i+1) for i in range(s)),Q(1,k+1))
        H=M(s,s,lambda i,j:Q(1,i+j+1))
        norm2=(ell*H.inv()*ell.T)[0]
        check(norm2,s*s if name=='right-Radau' else 2*s*(s+1))
        check(Rin,0 if name=='right-Radau' else (-1)**s)
print('collocation quotient exactness: both families s=1..12')

# Complex minimax boundary certificates.
check(S.Abs(1/(1-I*y)-Q(1,2))**2,Q(1,4))
A,b,_=methods['RadauIIA2']
ell=b.T*A.inv()
P=ell*(S.eye(2)-z*A).inv()
D=1+t/9+t*t/36
den=1-2*z/3+z*z/6
matcheck(P,M([[3*z/4,1-5*z/12]])/den)
a,d=S.symbols('a d',real=True)
Pv=P.subs(z,I*y)
dist=sum((Pv[i]-v)*S.conjugate(Pv[i]-v)/b[i] for i,v in enumerate([a,d]))
formula=4*a*a/3+4*d*d+(4-8*d+t*(Q(13,9)+4*a/3-8*d/9))/D
check(dist,formula.subs(t,y*y))
check(formula.subs({a:0,d:Q(1,2)}),1+t/D)
check(Q(13,4)-(1+t/D),(t-6)**2/(16*D))
check(formula.subs({a:-Q(3,4),d:Q(1,2)}),Q(7,4))
center=M([[-Q(3,4),Q(1,2)]])
pplus=P.subs(z,I*sqrt(6));pminus=P.subs(z,-I*sqrt(6))
matcheck(center,(pplus+pminus)/3+P.subs(z,0)/12)
print('RadauIIA2: RHP poles, real-axis radius squared 1,',
      'midpoint LHP radius squared 13/4, optimal LHP radius squared 7/4')
zz=S.Symbol('zz')
roots=S.solve(den.subs(z,zz),zz)
assert len(roots)==2 and all(S.re(r)>0 for r in roots)

A,b,_=methods['Gauss2']
ell=b.T*A.inv()
P=ell*(S.eye(2)-z*A).inv()
U=S.simplify(P[0]+P[1]); V=S.simplify(P[1]-P[0])
den=1-z/2+z*z/12
check(U,z/den);check(V,sqrt(3)*(2-z)/den)
zz=S.Symbol('zz')
roots=S.solve(den.subs(z,zz),zz)
assert len(roots)==2 and all(S.re(r)>0 for r in roots)
D=1+x+x*x
H=12*x*(4*x*x-2*x+1)/D**2
F=4*x**4-8*x**3-9*x*x+5*x-1
check(S.diff(H,x),-12*F/D**3)
check(F.subs(x,Q(8,3)),-Q(89,81))
# F' in terms x=2+u has all strictly positive coefficients.
assert all(i>0 for i in S.Poly(S.diff(F,x).subs(x,2+w),w).all_coeffs())
cubic=4*x**3-9*x*x-3*x-1
assert all(i>0 for i in S.Poly(cubic.subs(x,Q(8,3)+w),w).all_coeffs())
UV=[U.subs(z,I*y),V.subs(z,I*y)]
Himag=sum(S.im(v)**2 for v in UV)
check(Himag,H.subs(x,y*y/12))
aco=-6*x/D; dco=sqrt(3)*(2+4*x)/D
check(S.re(UV[0]),aco.subs(x,y*y/12))
check(S.re(UV[1]),dco.subs(x,y*y/12))
dist=sum((v-c)*S.conjugate(v-c) for v,c in zip(UV,[a,d]))
formula=a*a+d*d+(12-4*sqrt(3)*d+12*(4+a-2*sqrt(3)*d/3)*x)/D
check(dist,formula.subs(x,y*y/12))
A0=12-4*sqrt(3)*dco
B0=12*(4+aco-2*sqrt(3)*dco/3)
K=H-aco**2-dco**2
check(K,12*cubic/D**2)
# Independent polynomial remainder verifies the double-root certificate.
num=S.together(K*(1+w+w*w)-A0-B0*w-K*(w-x)**2).as_numer_denom()[0]
assert S.rem(num,F,x)==0
print('Gauss2: real-axis radius squared 3, exact optimal LHP certificate quartic PASS')
# Numeric display only: all previous statements were exact.
root=next(r for r in S.nroots(F,n=25) if S.im(r)==0 and r>0)
rr=S.N(H.subs(x,root),12)
ac=S.N(aco.subs(x,root),12); dc=S.N(dco.subs(x,root),12)
mu1=S.N((-ac-(2*sqrt(3)-dc))/2,12)
mu2=S.N((-ac+(2*sqrt(3)-dc))/2,12)
print('Gauss2 illustrative decimal x, radius squared, correction:',root,rr,mu1,mu2)
print('PASS')
