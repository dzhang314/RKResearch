"""One exact local place witnesses all ordered contact/live/live minors."""
from itertools import permutations
from hashlib import sha256
from math import comb
import sympy as s
from flint import nmod_poly,nmod_mat
Y=s.symbols('Y')
F=s.Rational
def J(n):
    return s.Poly(sum(F((-1)**(n-j)*comb(n,j)*comb(n+j+1,n),comb(2*n+1,n))*Y**j for j in range(n+1)),Y,domain='QQ')
a,b=J(5),J(6)
assert all(s.integrate(Y**(j+1)*a.as_expr(),(Y,0,1))==0 for j in range(5))
assert all(s.integrate(Y**(j+1)*b.as_expr(),(Y,0,1))==0 for j in range(6))
curve=s.Poly(s.cancel((a.as_expr()*b.as_expr().subs(Y,3*Y/2)-
                      b.as_expr()*a.as_expr().subs(Y,3*Y/2))/Y),Y,domain='QQ').monic()
fac=curve.factor_list()[1]
assert curve.degree()==10 and len(fac)==1 and fac[0][0].monic()==curve and fac[0][1]==1
G=(Y-1)*(Y-F(1,2))*(Y**4-2*Y**3+F(14,11)*Y**2-F(3,11)*Y+F(1,66))
assert s.gcd(s.Poly(G,Y),s.Poly(G.subs(Y,3*Y/2),Y)).degree()==0
l,t=s.symbols('ell t')
f=Y*(Y-l)
I=lambda a,u:s.integrate(a,(Y,0,u))
assert s.factor(I(f,t)*I(Y*f,l)-I(Y*f,t)*I(f,l)-l**3*t*t*(t-l)**2/24)==0
p,r=100019,64871
assert s.isprime(p)
def mp(k):
    return nmod_poly([int(v.p)%p*pow(int(v.q),-1,p)%p for v in k.all_coeffs()[::-1]],p)
c=mp(curve)
assert c.degree()==10 and c(r)==0 and c.derivative()(r)!=0
u,v=mp(a),mp(b)
assert u(r)!=0
m=3*r*pow(2,-1,p)%p
q=v-int(v(r))*pow(int(u(r)),-1,p)*u
assert q.degree()==6 and q.gcd(q.derivative()).degree()==0
nodes=[15107,46145,47297,54207,64871,99887]
assert len(set(nodes))==len(nodes)==6 and all(q(j)==0 for j in nodes)
assert r in nodes and m in nodes and r!=m and 0 not in nodes and 1 not in nodes
def ib(z):
    return (z**4*pow(4,-1,p)-(r+m)*z**3*pow(3,-1,p)+r*m*z*z*pow(2,-1,p))%p
assert ib(m)!=0
E=lambda y:[pow(y,j,p)for j in range(1,5)]
Jp=lambda y:[pow(y,j+1,p)*pow(j+1,-1,p)%p for j in range(1,5)]
vals=[]
for a,l,t in permutations(nodes,3):
    if a==m:continue
    c=-ib(a)*pow(ib(m),-1,p)
    row=[(u+c*v)%p for u,v in zip(E(a),E(m),strict=True)]
    M=[row,E(l),Jp(l),Jp(t)]
    det=int(nmod_mat(M,p).det())
    # Independent exact four-by-four Leibniz calculation.
    from math import prod
    test=sum((-1)**sum(w[i]>w[j] for i in range(4) for j in range(i+1,4))*
             prod(M[i][w[i]] for i in range(4)) for w in permutations(range(4)))%p
    assert det==test and det!=0
    vals.append((a,l,t,det))
assert len(vals)==100
print('irreducible monic degree-ten chord and exact primal-zero incompatibility')
print('good simple place',p,'r,m',r,m,'all six distinct nonzero nodal residues',nodes)
print('all 100 ordered distinct retained/first-live/second-live determinants nonzero')
print('ordered field receipt sha256',sha256(repr(vals).encode()).hexdigest())
