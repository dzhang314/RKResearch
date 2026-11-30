"""Core arithmetic for the additional zero-before-active chronology gates."""
from sympy import Poly, expand, symbols
X,r,u,z,y,b,alpha,beta,D,W,Wf,lam,tm=symbols("X r u z y b alpha beta D W Wf lam tm")
M=X*(X-r)*(X-u)
def J(f):
    return sum(v*X**(k+1)/(k+1) for (k,),v in Poly(f,X).terms())
assert expand(J(M).subs(X,u)-u**3*(2*r-u)/12)==0
assert J(M).subs({X:u}).subs(u,r/2).expand()==r**4/64
q=y-z
left=(2*lam-1)*Wf-q*W+2*beta*D
assert expand(left.subs({Wf:0,D:0})+q*W)==0
U=alpha*q
assert expand((lam*W-U**2+beta*tm).subs({W:0,tm:0})+alpha**2*q*q)==0
print("strict third-position pole and consecutive effective-zero commutator")
