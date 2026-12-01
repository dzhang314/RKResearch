"""Exact one-interleaved chronology: cardinal cancellation and guarded fifth determinant."""
import sympy as S

Q = S.Rational
eq = lambda f, g=0: S.cancel(f-g) == 0
Y,p,t,r,s = S.symbols('Y p t r s')
bp,bt,br,bs,k,xi,l,K,M = S.symbols('Rp Rt Rr Rs k xi lambda K M')

def I(f,x):
    return sum(a*x**(int(m[0])+1)/(int(m[0])+1) for m,a in S.Poly(f,Y).terms())

def ell(j,x):
    return S.prod((x-z)/(j-z) for z in (p,t,r) if z!=j)

cp,ct,cr=[S.factor(bs*ell(x,s)/b) for x,b in ((p,bp),(t,bt),(r,br))]
Zp=lambda y,b: b*(t-y)/(bp*(t-p))
Zt=lambda y,b: b*(y-p)/(bt*(t-p))
assert eq(Zp(s,bs),cp+cr*Zp(r,br))
assert eq(Zt(s,bs),ct+cr*Zt(r,br))
assert eq(cr*br*(r-p)*(r-t),bs*(s-p)*(s-t))
q=Y*(Y-p)*(Y-t)/(r*(r-p)*(r-t))
assert (q.subs(Y,p),q.subs(Y,t),S.cancel(q.subs(Y,r)))==(0,0,1)
Gs=I(q,s)-Zp(s,bs)*I(q,p)-Zt(s,bs)*I(q,t)
Gr=I(q,r)-Zp(r,br)*I(q,p)-Zt(r,br)*I(q,t)
G=I(q,s)-cp*I(q,p)-ct*I(q,t)-cr*I(q,r)
assert eq(Gs-cr*Gr,G)
# Original s-before-r and self-r zero columns, and the paid latent profile.
s_zero=Gs+K*M
r_zero=Gr+(K/cr)*M-l*q.subs(Y,s)
assert eq(s_zero-cr*r_zero,G+cr*l*q.subs(Y,s))
Ds=q.subs(Y,s)-cr
phi=cr*(s-r)
assert eq(k*phi+xi*Ds-xi*q.subs(Y,s),cr*(k*(s-r)-xi))
print('actual missing future column at s and self column at r force xi=kappa(1-r), at either old cubic rank')

# Work in units s=1. d_j are the actual differences of the nodal moments.
u,e,z0,z1=S.symbols('u e z0 z1')
def top(D,f,g,claim):
    E=[S.Integer(0)]+[S.factor(D[j+1]-D[j]) for j in range(1,5)]+[z0,z1]
    for h in (f,g):
        assert eq(sum(D[j]*h[j] for j in range(1,5)))
        assert eq(sum(E[j]*h[j] for j in range(1,5)))
    def part(h):
        a=S.factor(sum(h[j]*E[j+1]/(j+1) for j in range(1,5)))
        b=S.factor(sum(h[j]*E[j+2]/(j+1) for j in range(1,5))-e*a)
        return a*u*u+b*u
    pd=S.Poly(sum(g[j]*u**(j+1)/(j+1) for j in range(1,5))*part(f)-
              sum(f[j]*u**(j+1)/(j+1) for j in range(1,5))*part(g),u)
    c7,c6=map(S.factor,(pd.nth(7),pd.nth(6)))
    assert pd.degree()==7 and c7!=0
    assert eq(c7,claim) and eq(c6,-(e+1+r)*c7)

D=[S.Integer(0),S.Integer(1)]
for j in range(1,5):
    D.append(S.factor(-(j+1)*k*r*D[-1]/(1-(j+1)*k)))
E=[S.Integer(0)]+[S.factor(D[j+1]-D[j]) for j in range(1,5)]
B=S.Matrix([[D[1],D[2]],[E[1],E[2]]])
assert eq(B.det(),-2*k*k*r*r/((2*k-1)**2*(3*k-1)))
f1,f2=(B.inv()*S.Matrix([-D[3],-E[3]])).applyfunc(S.factor)
g1,g2=(B.inv()*S.Matrix([-D[4],-E[4]])).applyfunc(S.factor)
top(D,[0,f1,f2,1,0],[0,g1,g2,0,1],
    12*k**5*r**4/(5*(2*k-1)*(3*k-1)**2*(4*k-1)**2*(5*k-1)))
print('generic fifth polynomial is nonzero degree seven, highest ratio -(p+t+r+1+r)')

for kk,D,f,g,cc in [
    (Q(1,2),[0,0,1,3*r,6*r*r,10*r**3],[0,3*r*r,-3*r,1,0],[0,8*r**3,-6*r*r,0,1],r**3/5),
    (Q(1,3),[0,0,0,1,4*r,10*r*r],[0,1,0,0,0],[0,0,6*r*r,-4*r,1],Q(1,10))]:
    assert all(eq((1-(j+1)*kk)*D[j+1]+(j+1)*kk*r*D[j]) for j in range(1,5))
    top(D,f,g,cc)
    print('singular',kk,'retains the fifth collision at original r')

# At quarter d1=d2=d3=0. These moments give c_j=ell_j(1)/j.
qq=[p,t,r]
for j in range(1,4):
    assert eq(sum(ell(y,1)*y**(j-1) for y in qq),1)
assert eq(S.integrate(Y*(Y-1)*Y,(Y,0,1)),-Q(1,12))
for st in (1,2):
    # Covers powers 1..4 (k=1/5) and 2..5 (k=0), using a fourth node.
    grid=[p,t,r,S.Integer(1)]
    vand=S.Matrix([[x**j for x in grid] for j in range(st,st+4)]).det(method='domain-ge')
    assert eq(vand,S.prod(x**st for x in grid)*S.prod(z-x for i,x in enumerate(grid) for z in grid[i+1:]))
print('quarter propagates one clock/weight ratio to forbidden -1/12 moment; zero and fifth resonance fail distinct Vandermonde')
