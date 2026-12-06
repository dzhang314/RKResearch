from scalar_profile import *
from bernstein import *
import core,algebra
ctx.prec=320
A=((),(Q(1,2),),(Q(0),Q(1,2)),(Q(0),Q(0),Q(1)));b=tuple(Q(x)for x in ('1/6','1/3','1/3','1/6'))
R,_=defect(A,b,4);S,L1,L2,rel=group_trees((A,b),4,core);assert R==S
r=algebra.Algebra([],[]);T=(tuple(tuple(r.const(x)for x in row)for row in A),tuple(r.const(x)for x in b))
z=exact_grouped(r,T,4);assert {m:v[0]for m,v in z.items()}==R
assert group_algebra_trees(r,T,4,core,algebra)==z
for R,p,low,up in [({(1,1,1,1):Q(1),(2,2):Q(-1)},4,1,1),({(1,1,1,1):Q(1),(1,1,2):Q(2),(2,2):Q(-1)},4,2,2),({(1,):Q(1)},1,1,1),({(1,1):Q(1),(2,):Q(-1)},2,2,2),({(1,1,1,1):Q(1),(1,1,2):Q(2),(2,2):Q(-2)},4,Q(3,2),Q(3,1))]:
 L=sum(map(abs,R.values()),Q(0));V,mask=walsh(R,p,False);z=max_scalar(R,p,V,mask,L)
 assert z['upper']>=low and z['lower']<=up and z['resolved'],z
 print(R,L,V,sign_consistency(R,p),z)
# Independently reconstruct all exact Bernstein coefficients on a rational
# box, and on each half of both axes. Check every outward interval.
R={(1,1,1,1):Q(-2,3),(1,1,2):Q(7,13),(2,2):Q(1,5),(1,3):Q(-1,17),(4,):Q(3,19)}
X,N=initial(R,4);B=blocks(R,4)
def exactB(M,m,lo,hi,j):
 return sum(Q(math.comb(m,r)*math.comb(j,r),math.comb(M,r))*lo**(m-r)*(hi-lo)**r for r in range(min(m,j)+1))
def verify(X,box):
 for k,P in enumerate(B):
  for i,j in itertools.product(*[range(n+1)for n in N]):
   a=sum(c*exactB(N[0],m.count(1),*box[0],i)*exactB(N[1],m.count(2),*box[1],j)for m,c in P.items())
   assert Q(X[0][k,i,j])<=a<=Q(X[1][k,i,j])
box=((Q(0),Q(1)),(Q(-1),Q(1)))
verify(X,box)
for ax in (0,1):
 for k,Z in enumerate(split(X,ax)):
  a,b=box[ax];m=(a+b)/2;verify(Z,(*box[:ax],(a,m)if k==0 else(m,b),*box[ax+1:]))
print('Independent exact rational Bernstein coefficient and subdivision checks passed.')
