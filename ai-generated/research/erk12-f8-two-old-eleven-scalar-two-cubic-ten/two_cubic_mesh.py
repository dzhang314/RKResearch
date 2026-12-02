"""Two actual cubic directions: scalar elimination of true t and r fourth."""
from fifth_mesh import *

def make_two(p,s,u,t,r):
 K=X*(X-1);Y=X/p;T=t/p;V=r/p
 A=[(Y-V)*(Y**(k+2)/(k+2)-Y**(k+3)/(k+3))*K for k in (0,1)]
 B=[(Y-V)*(Y-T)*Y**(k+1)*(Y-1)*K for k in (0,1)]
 M=[[J(a,j)-J(b,j)*X for j in range(5)]for a,b in zip(A,B)]
 M.append([J((Y-V)*Y*Y*K/2,j)+J((Y-T)*(Y-V)*Y*K,j)*X for j in range(5)])
 M.append([fmpq_poly([J(K*prod(X-v for v in [p,s,u,t,r]),j)])for j in range(5)])
 W=[(-1)**j*det([row[:j]+row[j+1:]for row in M])for j in range(5)]
 assert all(sum(x*y for x,y in zip(a,W)).is_zero()for a in M)
 I=lambda f:sum(w*J(f,j)for j,w in enumerate(W))
 A=[(Y-T)*(Y**(k+2)/(k+2)-Y**(k+3)/(k+3))*K for k in (0,1)]
 B=[(Y-V)*Y**(k+1)*(Y-1)*K for k in (0,1)]
 H=[[I(b),I(b*Y),I(a)]for a,b in zip(A,B)]
 H.append([-I(Y*(Y-V)*K),-I(Y*Y*(Y-V)*K),I((Y-T)*Y*Y*K/2)])
 F=det(H);assert F
 sf=F/F.gcd(F.derivative())
 q=sf.gcd(W[-1]);P=sf/q
 return P,W,F,q
