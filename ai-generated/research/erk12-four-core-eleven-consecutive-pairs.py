from sympy import symbols, expand, symmetrize
from itertools import permutations
a,b,c=symbols("a b c")
def E(a,b,c):
 def H(t):return -24*t**3+(30*b+45*a)*t**2-(60*a*b+20*a*a)*t+30*a*a*b
 return H(a)*(b-c)**2+H(b)*(a-c)**2+H(c)*(a-b)**2
from sympy import cancel,Poly
Q=Poly(cancel(a**4*b**3*c**3*E(1/a,1/b,1/c)),a,b,c)


u=Poly(1,a,b,c)
for r in permutations((a,b,c)):u*=Poly(Q.as_expr().xreplace(dict(zip((a,b,c),r))),a,b,c)
w,h,L=symmetrize(u.as_expr(),a,b,c,formal=True)

from sympy import Matrix,Rational,GF
from sympy.polys.rings import ring
p=101
M=Matrix(5,5,lambda i,j:Rational(1,(i+j+3)*(i+j+4))).inv()
assert all(t.is_Integer for t in M) and h==0
R,Y,f,n=ring('Y,f,n',GF(p))
one=R.one
Q=[R.zero]
for j,t in enumerate([-1,20,-120,300,-330],1):
    Q.append(t*n**(j-1)-(132+(pow(j,-1,p)-pow(6,-1,p))*f)*Q[-1])
A=(Q[5]-n**5).monic()
B=Y**4-Q[2]*Y**3-Q[3]*Y**2-Q[4]*Y-n**5
def red(t):
    return t.rem(B).rem(A)
sig=(Q[2]-Y,Y**2-Q[2]*Y-Q[3],-Y**3+Q[2]*Y**2+Q[3]*Y+Q[4])
from functools import lru_cache
@lru_cache(None)
def power(i,j,k):
    if i:return red(power(i-1,j,k)*sig[0])
    if j:return red(power(i,j-1,k)*sig[1])
    if k:return red(power(i,j,k-1)*sig[2])
    return one
def lift(w):
    return sum(int(t)*power(*I) for I,t in Poly(w,*[x for x,_ in L]).terms())
E=lift(w)
print('E',E.degrees(),flush=True)
V=R.zero
for i in range(5):
    ss=a**(4-i)*b*c*(b-c)**2+b**(4-i)*c*a*(a-c)**2+c**(4-i)*a*b*(a-b)**2
    q0,h,_=symmetrize(ss,a,b,c,formal=True);assert h==0
    V+=red((i+2)*n**i*lift(q0)*sum(int(M[j,i])*n**j*Y**(4-j) for j in range(5)))
print('V',V.degrees(),flush=True)
def det(rows,red):
    if len(rows)==1:return rows[0][0]
    return sum(red((-1)**i*x*det([r[:i]+r[i+1:] for r in rows[1:]],red)) for i,x in enumerate(rows[0]) if x)
def coeff(a,j,k):
    return R.from_dict({tuple(0 if h==j else m for h,m in enumerate(I)):t for I,t in a.items() if I[j]==k})
U,n0=ring('n',GF(p))
def norm(G):
    a=det([[coeff(red(G*Y**k),0,j) for j in range(4)] for k in range(4)],lambda t:t.rem(A))
    print('small',a.degrees(),flush=True)
    w=det([[coeff((a*f**k).rem(A),1,j) for j in range(4)] for k in range(4)],lambda t:t)
    return w.set_ring(U)
u=norm(E)
print('NE',u.degree(),min(i[0] for i in u),flush=True)
v=norm(V)
print('NV',v.degree(),min(i[0] for i in v),flush=True)
g=u.gcd(v)
assert (u.degree(),min(i[0] for i in u)) == (600,300)
assert (v.degree(),min(i[0] for i in v)) == (240,140)
assert g == n0**140
print('PASS: norm obstruction')
