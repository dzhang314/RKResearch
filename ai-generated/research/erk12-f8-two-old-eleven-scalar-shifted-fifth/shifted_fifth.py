"""Two original fifth mesh gates after the actual rank-two quartic profile."""
from polys import ar,sum_poly
from math import prod
from itertools import permutations

def dot(a,b):return sum(x*y for x,y in zip(a,b))
def solve(A,b):
 M=[list(row)+[q]for row,q in zip(A,b)]
 for i in range(len(M)):
  v=M[i][i];M[i]=[x/v for x in M[i]]
  for j in range(len(M)):
   if j==i:continue
   v=M[j][i];M[j]=[x-v*y for x,y in zip(M[j],M[i])]
 return [r[-1]for r in M]
def det(A):
 n=len(A)
 return sum((-1)**sum(p[i]>p[j]for i in range(n)for j in range(i+1,n))*prod(A[i][p[i]]for i in range(n))for p in permutations(range(n)))

def matrix(F,s,u,t,rho,al,be,ga):
 mul,lp,nd,ev,ip,J,dv=ar(F)
 z,o=F(0),F(1)
 yy=[o,s,u,t]
 rr=[o,al,be,ga]
 fs=[[z,z,z,o/3,-o/4],[z,z,o/2,-o/3],[z,z,o/2]]
 hv=[(v-rho)/((1-rho)*g)for v,g in zip(yy,rr)]
 D=lambda y:y*(y-1)
 dd=[[y*D(y),D(y),hh-y]for y,hh in zip(yy[1:],hv[1:])]
 M=[list(z)for z in zip(*dd)]
 assert len(M)==3
 ls=[v/((s-1)*(s-rho))for v in nd([o,rho])]
 l1=[v/((1-s)*(1-rho))for v in nd([s,rho])]
 T=[lp([a*ev(f,o)for a in l1],[b*al*ev(f,s)for b in ls])for f in fs]
 G=[[],[]]
 for j in (2,3):
  f=[ev(a,yy[j])/rr[j]-ev(b,yy[j])for a,b in zip(T,fs)]
  S=[row[:j-1]for row in M]
  G.append(solve(S[:j-1],f[:j-1]))
 H2=[yy[j]**2*D(yy[j])for j in range(1,4)]
 HV=[(yy[j]-1)*hv[j]for j in range(1,4)]
 f0=[z]*4+[o/4,-o/5]
 FF=[[],[]]
 L=[nd(v for j,v in enumerate(yy)if k!=j)for k in range(4)]
 for j,y in enumerate(yy):
  q=(ev(f0,y)+dot(H2,G[j]),dot(HV,G[j]))
  for k,v in enumerate(q):FF[k].append([w*v*rr[j]/ev(L[j],y)for w in L[j]])
 Int=list(map(lambda a:sum_poly(a,lp),FF))
 tocol=lambda W:solve([list(x)for x in zip(*M)],W)
 V=[]
 for A in [H2,HV]:
  V.append(tocol(A))
 def mix(f,w):return sum_poly([[b*v for b in a]for a,v in zip(f,w)],lp)
 C=[lp(T0,mix(T,v),-o)for T0,v in zip(Int,V)]
 B=[lp(f0,mix(fs,V[0]),-o),[-v for v in mix(fs,V[1])]]
 D=lp(mul(B[0],C[1]),mul(B[1],C[0]),-o)
 return D,B,C
