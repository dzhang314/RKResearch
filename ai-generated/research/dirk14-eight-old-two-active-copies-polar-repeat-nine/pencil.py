"""Exact 5x5 numerator algebra for moving the polar-repeat scalar attachment."""
from itertools import permutations
from flint import fmpq as Q,fmpq_poly as P, arb as A, arb_poly as AP,ctx
ctx.prec=700
z,o,r=P(),P([1]),P([0,1])
def mul(a,b):
    x=[z]*(len(a)+len(b)-1)
    for i,c in enumerate(a):
        for j,d in enumerate(b):x[i+j]+=c*d
    return x
def determinant(a):
    n=len(a)
    s=z
    for p in permutations(range(n)):
        q=o
        for i,j in enumerate(p):
            q=q*a[i][j]
            if not q:break
        s+=(-1)**sum(i>j for t,i in enumerate(p)for j in p[t+1:])*q
    return s
def data():
    # L0 monic = (2Y−1)(7Y²−7Y+1)/14.
    L0=P([-Q(1,14),Q(9,14),-Q(3,2),1])
    H0=P([1,-5,5])    # s/Y at amplitude 1
    g,h,_=H0.xgcd(L0);assert g==1
    mm=[(h*r**j%L0)[2]for j in range(3)]
    assert mm==[70,35,21]
    W=[z,o]
    for a in [o,r,2*r,3*r]:W=mul(W,[-a,o])
    W=[-w for w in W] # X(1−X)(X−r)(X−2r)(X−3r)
    L=[L0[j]*r**(3-j)for j in range(4)]
    V=mul(W,L)
    def I(p,k):return sum((x/(i+k+1)for i,x in enumerate(p)),z)
    mu=[I(W,j)for j in range(7)]
    nu=[I(V,j)for j in range(6)]
    M=[[mu[i+j]for j in range(4)]+[r**i*mm[i]]for i in range(3)]+[
        [nu[i+j]for j in range(4)]+[z]for i in range(2)]
    rhs=[-mu[i]for i in range(4,7)]+[-nu[4],-nu[5]]
    det=determinant(M)
    cs=[determinant([[rhs[i]if j==k else x for j,x in enumerate(row)]for i,row in enumerate(M)])
        for k in range(5)]
    # Check each Cramer identity exactly as a polynomial in rho.
    for a,b in zip(M,rhs):assert sum((u*v for u,v in zip(a,cs)),z)==det*b
    return DData(L0,mm,nu,det,cs[:4]+[det],cs[4])

class DData:
    def __init__(self,L0,mm,nu,det,cs,u):
        self.L0=L0;self.mm=mm;self.nu=nu
        self.det=det;self.cs=cs;self.u=u
    def f(self,r,x,lift):
        d=lift(self.det,r)
        tt=[lift(a,r)for a in self.cs]
        qq=sum(c*x**j for j,c in enumerate(tt))/d
        kc=-sum(lift(n,r)*sum((tt[j]*x**(j-i-1) for j in range(i+1,5)))
              for i,n in enumerate(self.nu[:4]))
        s=x*r*lift(self.u,r)/kc
        y=x/r
        bb=2*y*(56*y**4-112*y**3+73*y*y-17*y+1)
        cc=4*y**4*(y-1)**2*(7*y*y-7*y+2)
        return qq,s*s+bb*s+cc,kc,s
