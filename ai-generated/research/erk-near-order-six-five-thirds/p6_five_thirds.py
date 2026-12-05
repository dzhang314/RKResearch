"""Exact symbolic checks of the six-stage five-thirds obstruction."""
from pathlib import Path
import json,sympy as S
q=S.Rational
B=Path(__file__).resolve().parent
def main():
 A=S.zeros(6)
 a=S.symbols('a0:15');j=0
 for i in range(1,6):
  for k in range(i):A[i,k]=a[j];j+=1
 b=S.Matrix([S.symbols('b1:7')]);one=S.ones(6,1);c=A*one;C=S.diag(*c);d=A*c;beta=720*b*A
 u,v,k,w,x=[c[i]for i in range(1,6)];Z=A[3,2];D=d[2];E=d[3];B0=beta[4]*A[4,3];chi=(beta*A*A*d)[0];mu=(beta*A*d)[0]
 P=lambda x,n:x.applyfunc(lambda z:z**n)
 def eq(x,y):
  if isinstance(x,S.MatrixBase):assert all(S.expand(z)==0 for z in x-y)
  else:assert S.expand(x-y)==0
 eq(chi,B0*Z*D)
 eq(B0*k*(k-u)*(k-v),(beta*A*P(c,3))[0]-(u+v)*(beta*A*P(c,2))[0]+u*v*(beta*d)[0])
 eq(chi*v*(v-u),( (beta*A*A*P(c,2))[0]-u*mu )*D)
 eq(B0*((beta*C*A*d)[0]-w*mu),(k-w)*beta[3]*chi)
 V=A*A*d;eq(V[:4,0],S.zeros(4,1));eq(beta[4]*V[4],chi)
 eq(beta[4],720*b[5]*A[5,4]);eq(beta[3],720*(b[4]*A[4,3]+b[5]*A[5,3]))
 eq(beta[3]*beta[4]*A[4,3],B0*(720*b[4]*A[4,3]+720*b[5]*A[5,3]))
 # Stage-four support of P, cleared of the denominator chi.
 alpha=(beta*A*A*P(c,2))[0]-u*mu
 PP=(P(c,2)-u*c)*chi-alpha*d
 eq(PP[:3,0],S.zeros(3,1))
 eq((beta*A*PP)[0],B0*PP[3])
 # Taylor-order moments for the relevant exact flow.
 assert 24*q(1,120)==q(1,5) and 24*q(1,144)==q(1,6)
 H=S.Matrix([[q(1,4),q(1,5)],[q(1,5),q(1,6)]]);assert H.det()==q(1,600)>0
 xi=q(1,6)/q(1,5);bf=q(1,5)/xi**4;assert xi==q(5,6) and bf==q(1296,3125)
 assert H[0,0]-bf*xi**3==q(1,100)
 g=q(5,3);assert 2*g-2==q(4,3)>1 and (g-1)/2==q(1,3)
 assert 1-g-(g-1)/2==-1 and 3*(g-1)/2==1
 out=dict(exp_claim='5/3',head_collapse_exponent='1/3',positive_moment_determinant='1/600',recovered_last_clock=str(xi),recovered_last_weight=str(bf),recovered_shifted_fifth_weight='1/100',support_checks='all passed',proof_scope='all real 6-stage explicit tableaux, no exact lower-order assumptions')
 (B/'p6-five-thirds.json').write_text(json.dumps(out,sort_keys=True,indent=1)+'\n');print('symbolic checks passed')
if __name__=='__main__':main()
