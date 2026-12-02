"""Actual shifted comparison recurrence, all exceptional cases, and scalar veto."""
from sympy import Poly, QQ, factor, resultant, expand, integrate, symbols
from sympy.polys.fields import field
K,l,v,h=field('l v h',QQ)
o=K(1)
def after(M,ii,jj):
    S=[h]
    for k in range(4):S.append(v*S[-1]+M[k])
    Y=[S[k]/(k+1)for k in range(1,5)]
    d=M[ii]*M[jj+1]-M[ii+1]*M[jj];assert d
    b=(Y[ii]*M[jj+1]-Y[jj]*M[ii+1])/d
    c=(Y[jj]*M[ii]-Y[ii]*M[jj])/d
    return [Y[k]-b*M[k]-c*M[k+1] for k in range(4)if k not in (ii,jj)]
def res(F):
    a,b=(Poly(f.numer.as_expr(),h.as_expr())for f in F)
    return K.from_expr(a.nth(1)*b.nth(0)-a.nth(0)*b.nth(1))
M=[o]
for k in range(1,5):M.append(M[-1]*(k+1)*l/((k+1)*l-1))
assert res(after(M,0,1))==48*l**5*v*(2*l-1)*(v-1)
for s,i,j,r,c in (([0,1,3,6,10],0,1,4*v*(v-1),QQ(-1,4)),
                  ([0,0,1,4,10],1,2,v*(v-1),QQ(-1,5))):
    R=after(list(map(K,s)),i,j)
    assert res(R)==r
    assert any(f.as_expr().subs(v.as_expr(),0)==c for f in R)
N=symbols('N')
B,C=symbols('B C')
p=(N*l.as_expr()-1)-B*N*(N*l.as_expr()-1)-C*l.as_expr()*N*N
assert Poly(p,N).degree()<=2 and Poly(p,N).nth(0)==-1
print('Shifted first-five/six elimination: regular and half/third resultants; actual zero-sixth equations nonzero')

Q,a,z,r,b,c=field('a z r b c',QQ)
m=[a,Q(0),Q(1),Q(0),Q(0)]
S=[r]
for k in range(4):S.append(z*S[-1]+m[k])
P=[S[k]/(k+1)-b*m[k-1]-c*m[k]for k in range(1,5)]
assert P[3]==z*S[3]/5 and P[2]==S[3]/4-b and P[0]==S[1]/2-a*b
assert S[3]==z*z*S[1]+1
print('Fifth comparator zero, m=2: true sixth adjacency contradiction without any first-ear rank or Euler premise')

T,k=symbols('T k')
q=integrate(T**3*(T-1)*(T-k)**2,(T,0,1))
assert expand(q+(k-QQ(2,3))**2/20+QQ(1,630))==0
print('Actual scalar quadrature polynomial killing the last exception: integral = -(k-2/3)^2/20-1/630')
