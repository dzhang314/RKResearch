from flint import fmpz_mpoly_ctx
from math import prod,factorial
from itertools import permutations
def calc():
 A=fmpz_mpoly_ctx.get(['t','w','h','u']);t,w,h,u=A.gens();z=A.constant(0);o=A.constant(1)
 def det(M):
  n=len(M);return sum(((-1)**sum(p[i]>p[j]for i in range(n)for j in range(i+1,n))*prod((M[i][v]for i,v in enumerate(p)),start=o)for p in permutations(range(n))),z)
 mu=[factorial(k)*prod((t+j for j in range(k+1,6)),start=o)for k in range(6)]
 m=[z,h]
 for j in range(1,6):m.append(w*m[-1]+mu[j])
 d5=det([[(j+1)*m[j],(j+1)*mu[j],(j+1)*mu[j+1],m[j+1]]for j in range(1,5)])
 def d6(H):
  n=[z,H]
  for j in range(1,6):n.append(u*n[-1]+m[j])
  return det([[(j+1)*n[j],(j+1)*m[j],(j+1)*m[j+1],n[j+1],m[j+1]]for j in range(1,6)])
 c=d6(z);p=d6(o);m_=d6(-o);a=p+m_-2*c;b=p-m_;disc=b*b-8*a*c;print('d5 and d6 coefficient sizes',*[len(v.to_dict())for v in(d5,a,b,c,disc)],flush=True)
 factors=d5.factor()[1];p=next(f for f,e in factors if len(f.to_dict())>10);assert all(e==1 and (f==t or f==t+5 or f==p)for f,e in factors);q,rem=divmod(disc,p);assert not rem and q;print('primitive fifth factor and exact discriminant quotient:',len(p.to_dict()),len(q.to_dict()))
if __name__=='__main__':calc()
