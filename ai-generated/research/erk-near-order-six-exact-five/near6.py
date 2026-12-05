"""Exact-order-five six-stage sequence approaching every sixth-order condition."""
from pathlib import Path
from functools import cache
import sys,math,json
import sympy as S
B=Path(__file__).resolve().parent
for p in (B.parent/'erk-near-order-p-stage-closure',B.parent/'near_order',B.parent.parent/'near_order'):
 if (p/'near_order.py').exists():sys.path.insert(0,str(p));break
from near_order import Q,fac,trees,weight
q=S.Rational
t=S.Symbol('t',positive=True)
F=lambda z:S.factor(S.cancel(z))
def make(T=t):
 u,v,w,x=T,q(1,4),q(2,3),1+T;c=[q(0),u,v,w,x,q(1)];nodes=(q(0),v,w,x,q(1));X=S.Symbol('X')
 bs=[]
 for i,xi in enumerate(nodes):
  P=S.Poly(math.prod(X-z for j,z in enumerate(nodes)if i!=j),X)
  bs.append(F(sum(a/(k[0]+1)for k,a in P.terms())/P.eval(xi)))
 b=S.Matrix([[bs[0],0,*bs[1:]]])
 X=(5*w-2)/(120*v*(w-v));Y=(2-5*v)/(120*w*(w-v));P=b[4]*(1-x)
 a=F(w*(w-v)/(3*v*v*(2-5*v)));k=F(Y/P);n=F((X-b[3]*(1-w)*a)/P)
 A=S.zeros(6);A[1,0]=u;A[3,2]=a;A[4,2]=n;A[4,3]=k
 A[5,4]=F(P/b[5]);A[5,3]=F((b[3]*(1-w)-b[4]*k)/b[5]);A[5,2]=F((b[2]*(1-v)-b[3]*a-b[4]*n)/b[5])
 for i in range(2,6):
  A[i,1]=F((c[i]**2/2-sum(A[i,j]*c[j]for j in range(2,i)))/u)
  A[i,0]=F(c[i]-sum(A[i,j]for j in range(1,i)))
 return A,b
def exact_weights(A,b):
 @cache
 def ph(T):
  if not T:return S.ones(6,1)
  p=S.ones(6,1)
  for U in T:p=p.multiply_elementwise(ax(U))
  return p
 @cache
 def ax(T):return (A*ph(T)).applyfunc(F)
 return lambda T:F(fac(T)*(b*ph(T))[0]-1)
def main():
 A,b=make();W=exact_weights(A,b)
 residuals={}
 for n in range(1,7):
  res=[W(T)for T in trees(n)]
  if n<=5:assert all(z==0 for z in res)
  else:
   expected=[-t/120,-t/120,-t*(35*t+4)/60,t/30,-t/120,0,0,t/5,0,-t*(35*t+4)/60,t/30,t/24,t/24,t*(35*t+4)/12,-t/6,t/24,0,0,-t,0]
   assert all(F(x-y)==0 for x,y in zip(res,expected))
  residuals[str(n)]=[{repr(T):str(R)}for T,R in zip(trees(n),res)]
 # Pole residues at every entry, and exact leading relative condition number of grade2.
 rr=A.applyfunc(lambda a:S.limit(t*a,t,0));rb=b.applyfunc(lambda a:S.limit(t*a,t,0))
 M=max(abs(a)for a in [*rr,*rb]);assert M==5
 s2=2*sum(abs(rb[i]*rr[i,j])for i in range(6)for j in range(i))
 assert s2==q(2,9)
 # All denominators have no positive zeros.
 den_factors=[]
 for z in [*A,*b]:
  if not z:continue
  f=S.denom(z);assert not S.Poly(f,t).count_roots(0,S.oo) or S.Poly(f,t).count_roots(0,S.oo)==1 and f.subs(t,0)==0
  den_factors.append(str(S.factor(f)))
 data=[]
 for D in (10,100,10**6,10**18,10**30):
  T=q(1,D);Ar=A.subs(t,T);br=b.subs(t,T)
  conv=lambda z:Q(int(S.numer(z)),int(S.denom(z)))
  Aq=[tuple(conv(Ar[i,j])for j in range(i))for i in range(6)];bq=[conv(z)for z in br]
  V=weight(Aq,bq)
  a=[fac(Z)*V(Z)-1 for n in range(1,7)for Z in trees(n)]
  assert a[:17]==[0]*17 and max(map(abs,a[17:]))==Q(1,D)
  M0=max(abs(z)for row in [*Aq,bq]for z in row)
  S2=2*sum(abs(bq[i]*Aq[i][j])for i in range(6)for j in range(i))
  # The exact worst perturbation of the second order residual, independent entrywise relative A uncertainty.
  eta=Q(1,D**3)
  Ap=[tuple(z*(1+eta*(1 if bq[i]*z>=0 else -1))for z in row)for i,row in enumerate(Aq)]
  Vp=weight(Ap,bq);assert 2*Vp(((),))-1==eta*S2
  Aabs=[tuple(map(abs,row))for row in Aq];Wa=weight(Aabs,tuple(map(abs,bq)))
  Um=max(fac(Z)*Wa(Z)for n in range(1,7)for Z in trees(n))
  data.append(dict(reciprocal_t=D,delta=float(Q(1,D)),delta_times_M=float(M0/D),relative_order2_Jac_scaled=float(S2/D**2),unsigned_monomial_max_scaled=float(Um/D**6),
                   adversarial_order2_check=str(eta*S2)))
 out=dict(b=list(map(str,b)),A=[[str(A[i,j])for j in range(i)]for i in range(6)],residuals=residuals,
          limit_scaled_max_entry=str(max(abs(a)for a in [*rr,*rb])),limit_scaled_order2_relative_sensitivity=str(s2),b_pole_residues=list(map(str,rb)),
          A_pole_residues=[[str(rr[i,j])for j in range(i)]for i in range(6)],finite=data,exact_symbolic_conditions=37,finite_checks=37*len(data))
 (B/'near6.json').write_text(json.dumps(out,sort_keys=True,indent=1)+'\n');print('exact p5',17,'p6 formulas',20,'finite checks',37*len(data))
if __name__=='__main__':main()
