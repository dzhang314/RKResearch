"""Exact reduced mesh paying all three original fifth-r channels."""
from fifth_mesh import *
from fifth import build

def make_all(p,s,u,r):
 K=X*(X-1);Y=X/p;Rr=r/p
 A=[(Y**(k+2)/(k+2)-Y**(k+3)/(k+3))*K for k in range(3)]
 B=[Y**(k+1)*(Y-1)*(Y-Rr)*K for k in range(3)]
 M=[[J(a,j)-J(b,j)*X for j in range(5)]for a,b in zip(A,B)]
 M.append([J(Y*Y*K/2,j)+J(Y*(Y-Rr)*K,j)*X for j in range(5)])
 W=[(-1)**j*det([r[:j]+r[j+1:]for r in M])for j in range(5)]
 assert all(sum(x*y for x,y in zip(a,W)).is_zero()for a in M)
 I=lambda f:sum(w*J(f,j)for j,w in enumerate(W))
 E4=prod(X-v for v in (p,s,u,r))
 den=I(K*E4);num=I(X*K*E4)
 g=[I(X*K*E4//(X-v))*den-I(K*E4//(X-v))*num for v in (s,u)]
 A=I((Y**3/3-Y**4/4)*K*(X-r));B=I((Y**2/2-Y**3/3)*K*(X-r))
 S,U=s/p,u/p
 F=(S*g[0]-U*g[1])*A-(S*S*g[0]-U*U*g[1])*B
 assert F.degree()<=12
 sf=F/F.gcd(F.derivative())
 h=sf.gcd(W[-1]*den);P=sf/h
 return P,W,F,h,num,den
