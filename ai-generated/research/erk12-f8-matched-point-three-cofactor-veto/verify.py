"""Exact scalar annihilator and discrete Gram treatment for a true common-factor test."""
from sympy import Matrix, Poly, QQ, Symbol, expand, factor, integrate, prod, simplify
T=Symbol("T")
w=T*(1-T)
I=lambda p:integrate(expand(p),(T,0,1))
nodes=[QQ(i,10)for i in range(11)]
active=nodes[:-1]
eo=[prod(t-q for q in active if q!=t)for t in active]
mom=[I(prod(T-q for q in nodes if q!=t))/prod(t-q for q in nodes if q!=t)
     for t in nodes]
assert all(mom)
assert all(sum(b*t**k for b,t in zip(mom,nodes))==QQ(1,k+1)for k in range(12))
assert I(prod(T-t for t in nodes))==0
xi=QQ(3,31)
V=[(T-xi)*T**k for k in range(3)]
def lead(f):return sum(f.subs(T,t)/e for t,e in zip(active,eo))
A=Matrix([[lead(v*T**k)for k in range(6,10)]for v in V])
assert A.rank()==3
N=A.nullspace()[0]
Theta=sum(n*T**k for k,n in zip(range(6,10),N))
assert Poly(Theta).degree()==9
assert all(lead(v*Theta)==0 for v in V)
M=Matrix([[I(w*T**(i+j))for j in range(5)]for i in range(5)])
def rep(S):
    rhs=Matrix([sum(b*(1-t)*t**(j+1)*S.subs(T,t)for b,t in zip(mom,nodes))for j in range(5)])
    cv=M.inv()*rhs
    ans=sum(v*T**j for j,v in enumerate(cv))
    assert all(I(w*T**j*ans)==rhs[j]for j in range(5))
    return ans
K=rep(Theta)
assert Poly(K).degree()<=4
assert (Theta-K)!=0
print('Three genuine test polynomials: exact ten-node pairing rank 3; complement contains degree-nine representative')
print('Original degree-up-to-fifteen discrete sums represented by the exact five-row positive Gram solve')
S=T**6-rep(T**6)
Omega=I(T*prod(T-t for t in nodes))
assert all(I(w*T**j*S)==0 for j in range(4))
assert I(w*T**4*S)==-Omega
print('Specialized P2 obstruction recovers shifted Jacobi Omega term, without degree-12 exactness')

x=Symbol("x")
s=QQ(3,2)
p=(s*x*x/2-x**3/3)/(s-1)
q=(x*x/2-p)/s
assert p+s*q==x*x/2 and expand(p+s*s*q-x**3/3)==0
raw=p+s**3*q-x**4/4-(1-s*s/2)*p
assert expand(raw+x*x*(x-s)**2/4)==0
print('Actual two-ear second quartic cross:',factor(raw))
