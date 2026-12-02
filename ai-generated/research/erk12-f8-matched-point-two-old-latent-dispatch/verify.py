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

F,s,t,w,x,y=field('s t w x y',QQ)
o=F(1)
sig1=s+t+w+x
sig2=s*t+s*w+s*x+t*w+t*x+w*x
sig3=s*t*w+s*t*x+s*w*x+t*w*x
sig4=s*t*w*x
q=y*y-sig1*y+sig2
D=(y-s)*(y-t)*(y-w)
assert y*y*q-sig3*y+sig4==D*(y-x)
def p(t0):return Poly(t0.as_expr(),y.as_expr())
assert factor(p(y*q).rem(p(D)).nth(2)+x.as_expr())==0
d=-s**3/2
B=(d/s+o/2)/(s-1);A=-o/2-B
e=2*d/3+(s*s/2+d-s**3/3-2*d/3)*(t-1)/(s-1)
f=-(s*s/2+d)*(t-1)/(2*(s-1))
R=(s/t)**3*(A*t*t/2+B*t**3/3)-(f-A*d-B*e)
assert R==-s**3*(s-t)*(t-1)/(4*t)
print('Zero fifth comparison m=2: original nonzero inverse-cube cubic residual',factor(R.as_expr()))
T,k=symbols('T k')
q=integrate(T**3*(T-1)*(T-k)**2,(T,0,1))
assert expand(q+(k-QQ(2,3))**2/20+QQ(1,630))==0
print('Actual scalar quadrature polynomial killing the last exception: integral = -(k-2/3)^2/20-1/630')
