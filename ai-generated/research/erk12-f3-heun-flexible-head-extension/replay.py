#!/usr/bin/env python3
"""Exact invariant-rooted-profile extension of the independent two-clock Heun veto."""
import sympy as S
from functools import lru_cache
from itertools import combinations
from math import prod

F=S.Rational
x,y,u,q,h,j=S.symbols("x y u q h j")
a,b,z=F(19,35),F(1,5),F(3,14)
K=lambda t:t*(t-1)
J=lambda t:-(1-t)**2*(2*t+1)/6
Jt=lambda t:-(1-t)**2*(3*t*t+2*t+1)/12
JJ=lambda t:-(1-t)**3*(1+t)/12
assert a*J(b)==Jt(b)
def setup(x,y,u=None,q=None):
    T=[a,b,x,y]
    B=S.zeros(4)
    low=S.Matrix([[K(t)for t in T[:2]],[t*K(t) for t in T[:2]]])
    B[1,0]=J(b)/K(a)
    B[2,:2]=(low.inv()*S.Matrix([J(x),Jt(x)])).T
    if q is None:
        tr=S.Matrix([[K(t)for t in T[:3]],[t*K(t)for t in T[:3]],[0,J(b),J(x)]])
        assert S.factor(tr.det()+F(2432,16078125)*(x-1)*(5*x-1)*(43*x-15))==0
        B[3,:3]=(tr.inv()*S.Matrix([J(y),Jt(y),JJ(y)+u])).T
    else:
        B[3,2]=q
        B[3,:2]=(low.inv()*S.Matrix([J(y)-q*K(x),Jt(y)-q*x*K(x)])).T
    return T,B.applyfunc(S.cancel)

alpha=S.symbols('alpha')
X=S.symbols('X')
D=(1-X+3*(1-1/alpha)*X*(1-X),3*X*(1-X)/alpha,3*X*X-2*X)
assert S.simplify(sum(D)-1)==0
assert S.simplify(alpha*D[1]+D[2]-X)==0
assert all(S.simplify(S.integrate(e,(X,0,1))-d)==0 for e,d in zip(D,[1-1/(2*alpha),1/(2*alpha),0]))
assert [S.simplify(d.subs(X,0))for d in D]==[1,0,0]
assert [S.simplify(d.subs(X,1))for d in D]==[0,0,1]
assert S.simplify(X*X-D[2]+2*X*(X-1))==0
assert S.simplify(X*X-alpha**2*D[1]-D[2]-(3*alpha-2)*X*(X-1))==0

# The two rough/profile cancellations are justified from original trees in
# README. Here check the spanning of their literal low-degree source polynomials.
base=[-2*X*(X-1)]+[S.expand(X**j-alpha**j*D[1]-D[2])for j in range(3,8)]
assert all(e.subs(X,0)==e.subs(X,1)==0 for e in base)
assert [S.degree(e,X)for e in base]==list(range(2,8))
base.append(X**3)
def coefs(z):
    return S.Matrix([[S.Poly(q,X).nth(j)for j in range(1,len(z)+1)]for q in z])
assert abs(S.factor(coefs(base).det()))==2
d0,d1,d2=S.symbols("d0 d1 d2")
mult=d0+d1*(1-X)+d2*(1-X)**2
assert S.factor(coefs(base+[X**6*mult,X**7*mult]).det())**2==4*d2**4
print("Literal low-tree decoder sources and the genuine quadratic span through degree nine.",flush=True)

INV=[0,1,3,4,5,6,8]
def actually(TL,BL,var):
    # The coefficient field contains every raw tap; alpha is a polynomial variable.
    af=S.QQ.frac_field(*var)
    qu=lambda v:af.from_sympy(S.sympify(v))
    zero,one=af.zero,af.one
    T=list(map(qu,TL)); B=[list(map(qu,row))for row in BL.tolist()]
    P=lambda *seq:S.Poly.from_dict({(i,):q for i,q in enumerate(seq)},alpha,domain=af)
    Apol=P(zero,one)
    @lru_cache(None)
    def n(t):return 1+sum(n(s)for s in t)
    @lru_cache(None)
    def trees(k):
        if k==1:return ((),)
        prior=[v for j in range(1,k)for v in trees(j)]
        def rec(i,r):
            if r==0:yield ();return
            for j in range(i,len(prior)):
                t=prior[j];ad=n(t)
                if ad>r:break
                for tail in rec(j,r-ad):yield (t,)+tail
        return tuple(rec(0,k-1))
    zeroP=P(zero);oneP=P(one)
    def pk(t):return len(t)==n(t)-1
    @lru_cache(None)
    def old23(t):
        if not t:return (oneP,oneP)
        u=Apol**(n(t)-1) if pk(t) else zeroP
        v=oneP
        for s in t:
            if not s:continue
            if not pk(s):return (u,zeroP)
            v=v*(Apol**(n(s)-2)).mul_ground(qu(F(n(s),2)))
        return u,v
    # This computes the actual raw recurrence without ever dividing a polynomial by alpha approximately.
    def de(t,v,intg=False):
        X=one-v
        if not t:return P(X) if intg else oneP
        old2,old3=old23(t)
        g0=X*X*(3*one/2-X) if intg else 3*X*(one-X)
        g1=X*X*(X-one) if intg else X*(3*X-2*one)
        return old2.exquo(Apol).mul_ground(g0)+old3.mul_ground(g1)
    @lru_cache(None)
    def stage(s):
        V=[oneP for _ in range(len(T))]
        for t in s:
            W=stage(t)
            comp=[p-de(t,tt)for p,tt in zip(W,T)]
            V=[old*(de(t,tt,True)+sum((v.mul_ground(w)for w,v in zip(row,comp)),zeroP)).mul_ground(qu(n(t)))
               for old,tt,row in zip(V,T,B)]
        return tuple(V)
    def raw(t):
        return [p-de(t,tt)for p,tt in zip(stage(t),T)]
    def prim(t,i):
        return de(t,T[i],True)+sum((p.mul_ground(v)for p,v in zip(raw(t),B[i])),zeroP)-P((one-T[i])**n(t)/n(t))


    U=[qu(sum(w*v for w,v in zip(row,[0]+[J(t)for t in TL[1:]]))-JJ(TL[i]))
       for i,row in enumerate(BL.tolist())if i]
    assert U[0]!=zero and U[1]!=zero
    j=len(T)-1
    diff=[]
    for t in trees(5):
        beta=prim(t,1).mul_ground(one/U[0])
        gamma=prim(t,2).mul_ground(one/U[1])
        at=beta+(gamma-beta).mul_ground((T[j]-T[1])/(T[2]-T[1]))
        diff.append(prim(t,j)-at.mul_ground(U[-1]))
    assert [v.degree()for v in diff]==[0,0,1,0,0,0,0,1,0]
    return [S.cancel(af.to_sympy(diff[i].rep.nth(0)))for i in INV]

T,B=setup(x,y,u)
Es=actually(T,B,(x,y,u))
E={i:S.Poly(e.as_numer_denom()[0],u)for i,e in zip(INV,Es)}
den=(x-y)*(43*x-15)*(y-1)**2*(5*y-1)*(215*x*x-14*x+23)
v=[S.cancel((E[0].nth(1)*E[i].nth(0)-E[i].nth(1)*E[0].nth(0))/den)for i in [3,8]]
assert all(e.is_polynomial(x,y)for e in v)
q5=4018191975*x**5-325735061*x**4-1571933694*x**3+338329218*x**2-128610617*x+15321315
assert S.Poly(S.resultant(*v,y),x).monic()==S.Poly((x-1)*(5*x-1)*(43*x-15)**2*(215*x*x-14*x+23)*q5,x).monic()
assert S.discriminant(215*x*x-14*x+23,x)<0
px=S.Poly(q5,x,domain=S.QQ).monic()
assert px.is_irreducible
af=S.QQ.algebraic_field((px,x))
def c(z):
    ans=af.zero
    for w in S.Poly(z,x).all_coeffs():ans=ans*af.unit+af.convert(w)
    return ans
def py(z):return S.Poly.from_dict({I:c(w) for I,w in S.Poly(z,y).terms()},y,domain=af)
g=py(v[0]).gcd(py(v[1])).monic()
assert g.degree()==1
y0=-g.rep.nth(0)
def evalxy(z):
    out=af.zero
    for w in py(z).rep.to_list():out=out*y0+w
    return out
f3,g3=[evalxy(E[3].nth(i))for i in [0,1]]
f8,g8=[evalxy(E[8].nth(i))for i in [0,1]]
assert g3!=af.zero and f8*g3-g8*f3!=af.zero
print('Head-independent generic prefix: invariant originals 4 and 9 reject the quintic fibre.',flush=True)

xs=F(15,43)
T,B=setup(xs,y,q=q)
Es=actually(T,B,(y,q))
E=[S.Poly(e.as_numer_denom()[0],q)for e in Es]
pr=[a.nth(1)*b.nth(0)-a.nth(0)*b.nth(1) for a,b in combinations(E,2)]
yg=S.Poly(S.gcd_list(pr),y).monic()
assert yg==S.Poly((y-1)**2*(5*y-1)*(43*y-15)*(491*y-127),y).monic()
ys=F(127,491)
g=S.Poly(S.gcd_list([e.as_expr().subs(y,ys)for e in E]),q).monic()
assert g.as_expr()==q-F(518064749748,28536943843451)
B=S.diag(B.subs({y:ys,q:-g.nth(0)}),S.zeros(1))
T=[a,b,xs,ys,z]
B[4,2]=h
B[4,3]=j
B[4,:2]=(S.Matrix([[K(t)for t in T[:2]],[t*K(t)for t in T[:2]]]).inv()
    *S.Matrix([J(z)-h*K(xs)-j*K(ys),Jt(z)-h*xs*K(xs)-j*ys*K(ys)])).T
Er=actually(T,B,(h,j))
L,R=S.linear_eq_to_matrix(Er,(h,j))
ids=[INV.index(i)for i in [0,3,8]]
assert L.rank()==2 and L.row_join(R).rank()==3
assert L.row_join(R)[ids,:].det()==F(126009618628608,11927020330427231544025)
print('Head-independent singular prefix: invariant originals 1,4,9 give the fourth-row rank 2/3.',flush=True)
