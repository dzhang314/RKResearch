"""Scalar fixed-bidegree Sylvester determinants; Newton interpolation without using multivariate resultants."""
from flint import nmod_poly as F
def evals(a,g,p):
 d=a.to_dict();powers=[pow(g,i,p)for i in range(a.degrees()[0]+1)];nv,nx=map(int,a.degrees()[1:]);z=[[0]*(nv+1)for _ in range(nx+1)]
 for(i,v,x),c in d.items():z[x][v]+=int(c)*powers[i]
 return [F([a%p for a in s],p)for s in z]
def step(f1,p):return F([int(t)for t in f1],p)
def scalar(a,b,p):
 m=len(a)-1;n=len(b)-1;a,b=F(a,p),F(b,p);ma,nb=a.degree(),b.degree()
 if ma<0 or nb<0 or (ma<m and nb<n):return 0
 return int(a.resultant(b))*pow(int(a.leading_coefficient()),n-nb,p)*pow(int(b.leading_coefficient()),m-ma,p)*(-1 if (m-ma)*n%2 else 1)%p
def interp(ys,p):
 u=F([],p);basis=F([1],p);z=F([0,1],p);j=0
 while ys:
  u+=basis*ys[0];ys=[(b-a)%p for a,b in zip(ys,ys[1:])];basis=basis*(z-j)*pow(j+1,-1,p);j+=1
 return u
