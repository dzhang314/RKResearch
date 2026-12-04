import sympy as sp
from functools import lru_cache
from fractions import Fraction
from random import Random
Z=sp.S
def trees(maxorder):
    out=[(),[()]]
    def build(total,bank,start):
       if total==0:
         yield ();return
       for n in range(start,len(bank)):
         k,t=bank[n]
         if k>total:break
         for tail in build(total-k,bank,n):yield (t,)+tail
    for n0 in range(2,maxorder+1):
       bank=[(k,t) for k in range(1,n0) for t in out[k]]
       out.append(list(build(n0-1,bank,0)))
    return [t for n in range(1,maxorder+1) for t in out[n]]
def tree_size(t):return 1+sum(tree_size(c) for c in t)
def factorial(t):return tree_size(t)*sp.prod(factorial(c) for c in t)
def weights(A,trees):
    u=sp.ones(A.rows,1)
    @lru_cache(None)
    def wt(tree):
       v=u
       for child in tree:v=v.multiply_elementwise(A*wt(child))
       return v
    return [wt(t) for t in trees]
def witness(n=21):
    rng=Random(17); theta=Z(2);cs=[Z(0),theta]+[Z(i-4)/3 for i in range(2,n-2)]+[theta,Z(1)]
    A=sp.zeros(n);A[1,0]=theta
    for i in range(2,n):
      for q in range(2,i):A[i,q]=Z(rng.randint(-2,2))/3
      A[i,1]=((cs[i]**2/2 if i!=n-2 else 0)-sum(A[i,q]*cs[q] for q in range(2,i)))/theta
      A[i,0]=cs[i]-sum(A[i,q] for q in range(1,i))
    tr=trees(5);wt=weights(A,tr);M=sp.Matrix.hstack(*wt).T;e=sp.eye(n)
    eq=M.col_join(e[n-2:n,:]);g=sp.Matrix([1/Z(factorial(t)) for t in tr]+[1,1]);assert eq.rank()==eq.row_join(g).rank()==15
    sol,pars=eq.gauss_jordan_solve(g);b=sol.subs({x:0 for x in pars}).T
    assert all(v==0 for v in M*b.T-g[:-2,:]);return A,b,tr,wt

e=sp.eye(5);o=sp.ones(5,1);j=3;s=4
rho,theta,beta,tau=sp.symbols('rho theta beta tau',nonzero=True)
c=sp.Matrix([0,theta,sp.Symbol('z'),theta,beta]);v=sp.Matrix(sp.symbols('v:5'));u=e[:,1]+e[:,j];split=e[j,:]-e[1,:]
S=e+(rho-1)*u*(e[1,:]-e[0,:])+tau*e[:,s]*split
iv=e+(1/rho-1)*u*(e[1,:]-e[0,:])-tau*e[:,s]*split
assert (iv*S-e).applyfunc(sp.cancel)==sp.zeros(5) and S*o==o
lhs=iv*(S*c).multiply_elementwise(S*v)-c.multiply_elementwise(v)
rhs=(rho-1)*theta*(v[1]-v[0])*u+(v[j]-v[1])*((rho-1)*theta*e[:,j]+tau*(beta-rho*theta)*e[:,s])
assert (lhs-rhs).applyfunc(sp.cancel)==sp.zeros(5,1)
vv=sp.Matrix([v[0],v[1],v[2],v[1],v[4]]);w=sp.Matrix(sp.symbols('w:5'));ww=sp.Matrix([w[0],w[1],w[2],w[1],w[4]])
lhs=iv*(S*vv).multiply_elementwise(S*ww)-vv.multiply_elementwise(ww)
assert (lhs-(rho-1)*(v[1]-v[0])*(w[1]-w[0])*u).applyfunc(sp.cancel)==sp.zeros(5,1)
print('generic transported product identities and inverse verified exactly, including the top-degree terminal correction')
A,b,ts,w=witness();n=A.rows;one=sp.ones(n,1);c=A*one;j=n-2;s=n-1;t=c[1];target=Z(-1);rho=target/t;tau=-(target-t)*b[j]/((c[s]-target)*b[s]);e=sp.eye(n);B=e[:,1]+e[:,j];D=e[j,:]-e[1,:]
assert len(ts)==17 and b[1]==-1 and b[j]==b[s]==1 and tau==Z(3)/2
assert A*c-c.multiply_elementwise(c)/2==-t**2*B/2
assert all(w0[j]==w0[1] for t0,w0 in zip(ts,w) if tree_size(t0)<=3)
for sh,expect in [(0,[-Z(280)/9,-Z(235)/18]),(tau,[])]:
    S=e+(rho-1)*B*(e[1,:]-e[0,:])+sh*e[:,s]*D;Ap=S*A*S.inv();bp=b*S.inv()
    assert Ap*one==c+(target-t)*B and all(not Ap[i,j] for i in range(n) for j in range(i,n))
    ww=weights(Ap,ts);vs=[sp.factor((bp*v0)[0]-1/Z(factorial(tr))) for tr,v0 in zip(ts,ww)]
    assert [v0 for v0 in vs if v0]==expect
print('rational order-five witness: full 17/17; without correction residuals -280/9 and -235/18; with tau=3/2 full 17/17')
