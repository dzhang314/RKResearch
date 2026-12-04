from init import *
from interdisc import *
def degree_certificate():
 A=fmpz_mpoly_ctx.get(['t','v','k']);t,v,k=A.gens();one=A.constant(1);zero=A.constant(0)
 N=[factorial(j)*prod((t+a for a in range(j+1,6)),start=one)for j in range(6)]+[k]
 D=[]
 for j in range(4):
  u=N[j+3]-v*N[j+2];b=N[j+2]-v*N[j+1];D.append([(j+2)*(j+3)*u,(j+2)*(j+3)*b,(j+2)*N[j+3]-(j+3)*v*N[j+2],-v**j])
 det=sum(((-1)**sum(pm[i]>pm[j]for i in range(4)for j in range(i+1,4))*prod((D[i][x]for i,x in enumerate(pm)),start=one)for pm in permutations(range(4))),zero)
 G=240*(1-v)**4-240*t*(1-v)**3*v+(96*t*t+24*t)*(1-v)**2*v*v+(-16*t**3+16*t)*(1-v)*v**3+(t**4-t*t)*v**4
 k,r=divmod(det,G);assert not r and k;return len(det.to_dict()),len(k.to_dict())
if __name__=='__main__':print('degree-five coefficient determinant and exact quotient',degree_certificate())
