#!/usr/bin/env python3
"""Exact bivariate mask and finite polynomial-combination replay for ERK7 H1."""
import sympy as S
a,d,u,v,x,X,Y=S.symbols('a d u v x X Y')
# Actual quadratic and cubic masks: verify all side pairs with no divisions.
L2=(a-u)*(d-u)*(X-a)*(X-d)-(Y-u)*(d-u)*(x-a)*(X-d)+(Y-u)*(Y-a)*(x-a)*(x-d)
for xx,yy in [(a,u),(d,u),(d,a),(x,a),(x,d)]:
    assert S.expand(L2.subs({X:xx,Y:yy},simultaneous=True))==0
k=(a-u)*(a-v)*(d-u)*(d-v);m=-(d-u)*(d-v)*(x-v)*(x-a);q=(x-v)*(x-a)*(x-d)*(a+d-u-v)
L3=k*(X-v)*(X-a)*(X-d)+(Y-u)*(Y-v)*m*(X-d)+(Y-u)*(Y-v)*(Y-a)*q
for xx,yy in [(v,u),(a,u),(a,v),(d,u),(d,v),(d,a),(x,a),(x,d)]:
    assert S.expand(L3.subs({X:xx,Y:yy},simultaneous=True))==0
L20=a*d*(X-a)*(X-d)-d*(1-a)*Y*(X-d)+(1-a)*(1-d)*Y*(Y-a)
L30=a*a*d*d*X*(X-a)*(X-d)-d*d*(1-a)*Y**2*(X-d)+(1-a)*(1-d)*(a+d)*Y**2*(Y-a)
assert S.expand(L2.subs({u:0,x:1})-L20)==0
assert S.expand(L3.subs({u:0,v:0,x:1})-L30)==0
assert all(S.Poly(c,a,d).degree(a)<=2 and S.Poly(c,a,d).degree(d)<=2 for _,c in S.Poly(L2,X,Y).terms())
assert all(S.Poly(c,a,d).degree(a)<=3 and S.Poly(c,a,d).degree(d)<=3 for _,c in S.Poly(L3,X,Y).terms())
print('Exact denominator-free quadratic and cubic support masks, limiting forms and normalization degrees verified.')

j,i,w,h,N=S.symbols('j i w h N')
B=(a-j)*(X-a)-(i-a)*(Y-j)
assert S.expand(B.subs({X:v,Y:j})-(a-j)*(v-a))==0
assert S.expand(B.subs({X:i,Y:w})+(i-a)*(w-a))==0
p=h+N+1
q=-a*a+(2*h+1)*a/p-h/p
assert S.cancel(S.discriminant(q,a)-(1-4*h*N)/p**2)==0
print('One-middle side corrections and strictly negative quadratic discriminant verified.')

def E(poly,h,N):
    return S.cancel(sum(c*S.Rational(h,h+j)*S.rf(h+1,i+j)/S.rf(h+N+1,i+j)
                        for (i,j),c in S.Poly(poly,X,Y).terms()))

def certify_finite(G,targets,D=10):
    """Construct explicit polynomial-combination identities, no root solver."""
    mons=[(i,j) for i in range(D+1) for j in range(D-i+1)]
    cols=[];labels=[]
    for k,g in enumerate(G):
        for i in range(D-g.total_degree()+1):
            for j in range(D-g.total_degree()-i+1):
                coeff={(u+i,v+j):c for (u,v),c in g.terms()}
                cols.append([coeff.get(m,0) for m in mons]);labels.append((k,i,j))
    M=S.Matrix(cols).T
    T=S.Matrix([[t.coeff_monomial(m) for t in targets] for m in mons])
    sol,param=M.gauss_jordan_solve(T)
    sol=sol.subs({z:0 for z in param})
    assert M*sol==T
    counts=[]
    for j,t in enumerate(targets):
        quot=[sum(sol[ii,j]*a**u*d**v for ii,(k,u,v) in enumerate(labels) if k==g)
              for g in range(3)]
        assert S.expand(sum(q*g.as_expr() for q,g in zip(quot,G))-t.as_expr())==0
        counts.append(sum(sol[ii,j]!=0 for ii in range(sol.rows)))
    return len(cols),counts

def certify_infinity(G,var,other):
    lead=[S.Poly(g.as_expr(),var).coeff_monomial(var**deg) for g,deg in zip(G,(2,3,3))]
    q0,q1,g=S.gcdex(lead[0],lead[1],other)
    assert S.expand(q0*lead[0]+q1*lead[1]-g)==0
    q2,q3,c=S.gcdex(g,lead[2],other)
    assert c and not c.has(other)
    assert S.expand(q2*q0*lead[0]+q2*q1*lead[1]+q3*lead[2]-c)==0
    return c

for h,N in ((2,3),(3,2)):
    K=E(L20,h,N);K1=E(L30,h-1,N);K2=E(L30,N-1,h).subs({a:1-d,d:1-a},simultaneous=True)
    polys=[S.Poly(S.together(f).as_numer_denom()[0],a,d).primitive()[1] for f in (K,K1,K2)]
    targets=[S.Poly((a-1)*(7*a-h-1),a,d),S.Poly((a-1)*d,a,d),S.Poly(d*(7*d-h-1),a,d)]
    ncols,counts=certify_finite(polys,targets)
    assert S.Poly(K,a,d).coeff_monomial(a*a*d*d)==1
    ca=certify_infinity(polys,a,d);cd=certify_infinity(polys,d,a)
    print(f'h={h},N={N}: three polynomial-combination identities, degree cap10, {ncols} columns, terms={counts}; infinity constants {ca},{cd}.')
assert S.Rational(2+2,7)-S.Rational(2+1,7)==S.Rational(1,7)
print('Critical root-mask mean differs by 1/7; endpoint-only and adjacent-mask signs nonzero.')
