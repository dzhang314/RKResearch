#!/usr/bin/env python3
"""Exact rational global certificates for unscaled 4-stage order-4 RK residual norms.

All positivity checks use exact Bernstein coefficients on rational rectangles;
numerical root approximations occur only after exact localization/uniqueness.
"""
from fractions import Fraction as F
from math import comb
from itertools import product
import sympy as S

U,V=S.symbols('U V')
D0=36*U*V-4*U-24*V+11
D=4*(1-4*U)*D0
N=56*U**2*V+16*U**2-180*U*V**2+172*U*V+22*U+120*V**2+41*V+6
Q=N/D
W=-(12*U*V+2*U-3*V+2)/15
L2=S.Rational(17,16)*(U**2+V**2+W**2)+Q**2
L2poly=S.Rational(17,16)*(U**2+V**2+W**2)
def rational(x):return F(int(x.p),int(x.q))
def initial_bernstein(expr,rect):
    p=S.Poly(expr,U,V);m,n=int(p.degree(U)),int(p.degree(V))
    a,b,c,d=rect
    # Transform power coefficients on rectangle to unit square power basis.
    cc=[[F(0)]*(n+1)for _ in range(m+1)]
    for (i,j),coef in p.terms():
        q=rational(coef)
        for k in range(i+1):
            x=q*comb(i,k)*a**(i-k)*(b-a)**k
            for l in range(j+1):cc[k][l]+=x*comb(j,l)*c**(j-l)*(d-c)**l
    # Separable power to Bernstein transform.
    w=[[sum(cc[i][j]*F(comb(k,i),comb(m,i))for i in range(k+1))for j in range(n+1)]for k in range(m+1)]
    return [[sum(w[k][j]*F(comb(l,j),comb(n,j))for j in range(l+1))for l in range(n+1)]for k in range(m+1)]
def split_vec(x):
    a=[x[0]];b=[x[-1]]
    while len(x)>1:
        x=[(u+v)/2 for u,v in zip(x,x[1:])];a.append(x[0]);b.append(x[-1])
    return a,b[::-1]
def split(B,axis):
    # De Casteljau midpoint subdivision; each child remains exact.
    if axis==0:
        rows,cols=zip(*[split_vec(list(v))for v in zip(*B)])
        return list(map(list,zip(*rows))),list(map(list,zip(*cols)))
    rows,cols=zip(*[split_vec(v)for v in B]);return list(rows),list(cols)
def positive(expr,rect,maxdepth=32):
    B=initial_bernstein(S.Poly(expr,U,V),rect)
    nodes=0;leaves=0;dep=0
    todo=[(B,0)]
    while todo:
        M,k=todo.pop();nodes+=1;dep=max(dep,k)
        if min(min(v)for v in M)>0:
            leaves+=1;continue
        assert max(max(v)for v in M)>0,(rect,k,'nonpositive whole rectangle')
        assert k<maxdepth,(rect,k,'inconclusive')
        a,b=split(M,k%2);todo.extend([(a,k+1),(b,k+1)])
    return nodes,leaves,dep

def cover(pfunc,xs,ys,skip):
    records=[]
    for i,j in product(range(len(xs)-1),range(len(ys)-1)):
        if skip(i,j):continue
        box=(xs[i],xs[i+1],ys[j],ys[j+1])
        r=positive(pfunc(box),box);records.append((i,j,r))
    return records

def generic():
    # All points in our small squares are nondegenerate. Verify reconstruction
    # and all nine grade-five residual formulas as rational identities.
    u,v=S.symbols('u v');D1=3-4*(u+v)+6*u*v
    b4=D1/(12*(1-u)*(1-v));b3=(2*u-1)/(12*v*(v-u)*(v-1));b2=(2*v-1)/(12*u*(u-v)*(u-1));b1=1-b2-b3-b4
    d=v*(v-u)/(2-4*u);d4=(3-4*v)*(1-u)/(2*D1)
    x=d/u;z=1/(24*b4*d);y=(d4-z*v)/u
    A=S.Matrix([[0,0,0,0],[u,0,0,0],[v-x,x,0,0],[1-y-z,y,z,0]])
    b=S.Matrix([[b1,b2,b3,b4]]);one=S.ones(4,1);c=S.Matrix([0,u,v,1]);C=S.diag(*c)
    def sq(x,n):return x.applyfunc(lambda k:k**n)
    def weight(x):return S.cancel((b*x)[0])
    cond=[(one,1),(c,S.Rational(1,2)),(sq(c,2),S.Rational(1,3)),(A*c,S.Rational(1,6)),
          (sq(c,3),S.Rational(1,4)),(C*A*c,S.Rational(1,8)),(A*sq(c,2),S.Rational(1,12)),(A**2*c,S.Rational(1,24))]
    for x,w in cond:assert S.cancel(weight(x)-w)==0
    U0=(5*u-2)/2;V0=(5*v-3)/3;ws=W.subs({U:U0,V:V0});qs=Q.subs({U:U0,V:V0})
    tests=[(A**3*c,120,-1),(C*A**2*c,30,S.Rational(1,4)),(A**2*sq(c,2),60,U0),(C*A*sq(c,2),15,-U0/4),
           (A*C*A*c,40,V0),(C**2*A*c,10,-V0/4),(A*sq(c,3),20,ws),(sq(c,4),5,-ws/4),(sq(A*c,2),20,qs)]
    for x,f,w in tests:assert S.cancel(f*weight(x)-1-w)==0
    print('Generic rational reconstruction: all eight order conditions and all nine relative residual formulas exact.',flush=True)

def l1():
    # Any improvement over the origin has |U|+|V|<3/20. W<0 on
    # this rectangle. On each sign quadrant, replace |Q| by Q for a valid lower bound.
    C=S.Rational(10,33);r=F(3,20);a=F(1,100)
    assert F(1,6)+r-r*r/4>F(10,33)
    def p(box):
        x,y,z,w=box;sx=1 if x>=0 else -1;sy=1 if z>=0 else -1
        assert x*y>=0 and z*w>=0
        return S.expand((S.Rational(5,4)*(sx*U+sy*V-W)-C)*D+N)
    xs=[-r,-a,F(0),a,r]
    res=cover(p,xs,xs,lambda i,j:i in (1,2)and j in (1,2))
    print('L1 outside central rectangle positivity:',res,flush=True)
    box=(-a,a,-a,a)
    print('L1 positive Q local:',positive(N,box),flush=True)
    # Smooth V derivative at W<0,Q>0 is U−1/4+Q_V.
    qv=S.diff(N,V)*D-N*S.diff(D,V)
    for sign in (-1,1):
        p0=(S.Rational(5,4)+sign*(U-S.Rational(1,4)))*D**2+sign*qv
        print('L1 strict derivative bound sign',sign,positive(p0,box),flush=True)
    q0=S.cancel(Q.subs(V,0));p0=3328*U**4-19968*U**3+37888*U**2-14208*U-17
    assert S.cancel(S.diff(q0,U)-S.Rational(13,12)+p0/(12*(4*U-11)**2*(4*U-1)**2))==0
    assert S.cancel(S.diff(q0,U,2)-40*(224*U**3-48*U**2-318*U+329)/((4*U-11)**3*(4*U-1)**3))==0
    # Second derivative strictly positive for |U|<=1/100; q0' > 0
    # there since q0'(-1/100)>0.
    assert 329-224*S.Rational(1,100)**3-48*S.Rational(1,100)**2-318*S.Rational(1,100)>0
    assert S.diff(q0,U).subs(U,-S.Rational(1,100))>0
    lo=-S.Rational(1193,10**6);hi=-S.Rational(1192,10**6)
    assert p0.subs(U,lo)>0 and p0.subs(U,hi)<0
    lo0=-S.Rational(119271311841333534488411,10**26);hi0=-S.Rational(119271311841333534488410,10**26)
    assert lo<lo0<hi0<hi and p0.subs(U,lo0)>0>p0.subs(U,hi0)
    root=min((z for z in S.nroots(p0,n=35)if abs(S.im(z))<1e-20),key=abs)
    value=(S.Rational(5,4)*(1-U-W)+Q).subs({U:root,V:0}) # includes fixed 5/4
    print('L1 unique isolated quartic root U',root,'V=0, total',S.N(value,25),flush=True)

def l2():
    # Candidate upper C2 and norm penalty bound confine all minimizers to square.
    C=S.Rational(27314,10**6);r=F(1,6)
    candidate=L2.subs({U:-S.Rational(29,500),V:-S.Rational(3,200)})
    assert candidate<C and S.Rational(16,17)*C<S.Rational(1,36)
    xs=[-r,F(-7,100),F(-9,200),r];ys=[-r,F(-1,40),F(-1,250),r]
    p=(L2poly-C)*D**2+N**2
    res=cover(lambda _:p,xs,ys,lambda i,j:i==1 and j==1)
    print('L2 outside localization rectangle positivity:',res,flush=True)
    box=(xs[1],xs[2],ys[1],ys[2])
    # Exact positive definite Hessian H-I on local rectangle. A rational
    # numerator for derivative of N^2/D^2 is obtained explicitly.
    grad=[S.expand(2*N*S.diff(N,x)*D-2*N**2*S.diff(D,x))for x in (U,V)]
    def H(i,j):
        x,y=(U,V)[i],(U,V)[j]
        return S.Poly(S.diff(L2poly,x,y)*D**4+S.diff(grad[i],y)*D-3*grad[i]*S.diff(D,y),U,V)
    h11=H(0,0)-S.Poly(D**4,U,V);h22=H(1,1)-S.Poly(D**4,U,V);h12=H(0,1)
    assert h12==H(1,0)
    print('L2 local H-I top diagonal positivity:',positive(h11,box),flush=True)
    print('L2 local H-I determinant positivity:',positive(h11*h22-h12*h12,box),flush=True)
    # Existence is by compactness; localization puts all minima strictly
    # inside box, so all gradients vanish. H>=I gives uniqueness and a
    # gradient-based rigorous distance estimate from a chosen rational point.
    x0=S.nsolve([S.diff(L2,U),S.diff(L2,V)],(U,V),(-.058,-.015),prec=55)
    print('L2 numerical stationary root',str(x0[0]),str(x0[1]),flush=True)
    # Use fixed rational center, independently certify closeness by squared gradient.
    center={U:-S.Rational(2884180527007993076549657,50000000000000000000000000),
            V:-S.Rational(1475405589717396413276013,100000000000000000000000000)}
    g=[S.cancel(S.diff(L2,x).subs(center))for x in (U,V)]
    bound=S.Rational(1,10**23)
    assert sum(z*z for z in g)<bound**2
    print('L2 exact rational center',center,'certified Euclidean error <',bound,flush=True)
    # Strong convexity also bounds the objective gap by ||grad(center)||²/2.
    value=S.Rational(17,16)+L2.subs(center)
    error=sum(z*z for z in g)/2
    assert error<bound**2/2
    print('L2 total squared minimum certified center value',S.N(value,40),'absolute error <',bound**2/2,flush=True)
    # Write explicit gradient polynomials; their common zero in box is exact definition.
    equations=[S.Poly(S.diff(L2poly,x)*D**3+g0,U,V)for x,g0 in zip((U,V),grad)]
    for i,p in enumerate(equations):print('L2 equation',i,'degree',p.total_degree(),'terms',len(p.terms()),flush=True)
if __name__=='__main__':
    generic();l1();l2()
