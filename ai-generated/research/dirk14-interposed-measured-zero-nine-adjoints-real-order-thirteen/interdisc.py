from flint import fmpz_mpoly_ctx
from itertools import permutations
from math import prod,factorial
def discr():
 A=fmpz_mpoly_ctx.get(['t','v','w']);t,v,w=A.gens();o=A.constant(1);z=A.constant(0)
 N=[factorial(k)*prod((t+j for j in range(k+1,6)),start=o)for k in range(6)]
 def det(h):
  a=[z,h]
  for j in range(1,6):a.append(w*a[-1]+N[j])
  R=[[(j+2)*(j+3)*(a[j+2]-v*a[j+1]),(j+2)*(j+3)*(N[j+2]-v*N[j+1]),(j+2)*a[j+3]-(j+3)*v*a[j+2],-v**j]for j in range(4)]
  return sum(((-1)**sum(pm[i]>pm[j]for i in range(4)for j in range(i+1,4))*prod((R[i][k]for i,k in enumerate(pm)),start=o)for pm in permutations(range(4))),z)
 c=det(z);p=det(o);m=det(-o);# twice the ordinary coefficients; discriminant x4
 a=p+m-2*c;b=p-m;disc=b*b-8*a*c
 G=240*(1-v)**4-240*t*(1-v)**3*v+(96*t**2+24*t)*(1-v)**2*v**2+(-16*t**3+16*t)*(1-v)*v**3+(t**4-t**2)*v**4
 q,r=divmod(disc,G);assert not r and q
 rows=[[(j+1)*v**j,(j+1)*N[j],(j+1)*N[j+1],v**(j+1)]for j in range(1,5)]
 dm=sum(((-1)**sum(pm[i]>pm[j]for i in range(4)for j in range(i+1,4))*prod((rows[i][k]for i,k in enumerate(pm)),start=o)for pm in permutations(range(4))),z)
 dq,rr=divmod(dm,G);assert not rr and dq
 return len(disc.to_dict()),len(q.to_dict()),len(dq.to_dict())
if __name__=='__main__':print('discriminant terms and exact quotient',discr())
