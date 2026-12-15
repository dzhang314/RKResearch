"""Fourth raw repeats the third clock: exact obstruction arithmetic."""
from sympy import ZZ,QQ
from sympy.polys.rings import ring
R,r,s,z=ring('r,s,z',QQ)
o=R.one
def J(f):
    return [0]+[v*QQ(1,i+1) for i,v in enumerate(f)]
def X(f):
    return [0]+f
def det(rows):
    if len(rows)==1: return rows[0][0]
    return sum((-1)**i*x*det([row[:i]+row[i+1:] for row in rows[1:]])
               for i,x in enumerate(rows[0]) if x)
H=[0,0,0,10*r,-15*r-5,6*r+9,-4*o]
T=[0,-o,20*z,-120*z**2,300*z**3,-330*z**4,132*z**5]
Q=[0,-r*s,r+s+r*s,-(1+r+s),o]
G,L=J(Q),J(X(Q))
def lam(f,extra=0):
 return sum((i+1)**extra*i*v*(r**(i-1)*s**2*(s-1)**2+(s-r)**2*r**2*s**2+s**(i-1)*r**2*(r-1)**2)
            for i,v in enumerate(f) if i)+(2**extra)*f[1]*(s-r)**2*(s-1)**2*(r-1)**2
assert not lam(G) and not lam(L)
E=lam(H).exquo(2*r**2*s**2)
P=lam(T); W=lam(T,1)-2*P
A=det([f[2:7] for f in (G,L,X(G),X(L),X(T))])
def row(i):
    p=3*i**2-2*(1+r+s)*i+(r+s+r*s)
    q=2*p+i*(6*i-2*(1+r+s))
    return [i*p,q,i*q]
B=det([row(i) for i in (o,r,s)])
D,Z,S,U=ring('z,s,r',ZZ)
def integral(f):
    return f.clear_denoms()[1].set_ring(D).primitive()[1]
e,p,w,a,b=map(integral,(E,P,W,A,B))
w=w.exquo(S*U*Z)
e=e.drop(Z)
def sat(f):
    factors=[t for g in f.ring.gens for t in (g,g-1)]
    if f.ring.ngens==2:
        s,r=f.ring.gens
        factors.append(s-r)
    for t in factors:
        while f and not f.rem(t): f=f.exquo(t)
    return f.primitive()[1]
def project(f):
    return sat(e.resultant(sat(f)))
B0=project(b.drop(Z))
print('B degree',B0.degree(),flush=True)
P0=project(w.resultant(p))
print('P degree',P0.degree(),flush=True)
assert P0.gcd(B0).degree()==0
A0=project(w.resultant(a))
print('A degree',A0.degree(),flush=True)
assert P0.gcd(A0).degree()==0
assert (P0.degree(),A0.degree(),B0.degree()) == (81,100,5)
print('PASS: both repeated-third resultants are coprime',flush=True)

from sympy import symbols, groebner, expand
from itertools import combinations
u,v,m,a,b=symbols('u v m a b')
p=113
def minors(y):
    T=[1]
    for j,k in enumerate([20,-120,300,-330],1):
        T.append((T[-1]-k*y**j)%p)
    assert 132*y**5%p==T[-1]
    J=[0,-v,v-u,u-m,m]
    N=[-2*v,4*v-3*u,5*u-4*m,6*m]
    rows=list(zip(J,N+[0],[0]+N,T))
    def det(rows):
        if len(rows)==1: return rows[0][0]
        return sum((-1)**i*x*det([r[:i]+r[i+1:] for r in rows[1:]])
                for i,x in enumerate(rows[0]) if x)
    return [expand(det([rows[i] for i in I])) for I in combinations(range(5),4)]
def check(y):
    polys=minors(y)
    assert list(groebner([f.subs({m:0,u:1}) for f in polys],v,modulus=p))==[1]
    assert any(f.subs({m:0,u:0,v:1})%p for f in polys)
    U,V,W=5*u-4,4*v-3*u,-2*v
    c=(-pow(6,-1,p)*U-a-b)
    def F(x): return -24*x**3+(30*b+45*a)*x**2-(60*a*b+20*a*a)*x+30*a*a*b
    E=F(a)*(b-c)**2+F(b)*(a-c)**2+F(c)*(a-b)**2
    polys=[f.subs(m,1) for f in polys]+[6*a**3+U*a**2+V*a+W,
              6*(a*a+a*b+b*b)+U*(a+b)+V,E]
    A=list(groebner(polys,b,a,v,u,order='grevlex',modulus=p))
    assert A==[1]
roots=[y for y in range(p) if (132*y**5-330*y**4+300*y**3-120*y*y+20*y-1)%p==0]
assert roots==[7,21,57,93,107]
for y in roots: check(y)
print('PASS: the repeated-last projective system has no residue solution')