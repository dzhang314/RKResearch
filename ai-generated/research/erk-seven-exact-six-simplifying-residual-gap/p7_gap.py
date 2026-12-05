"""Exact support-polynomial and finite-tree replay for the order-seven gap in two exact-six classes."""
from pathlib import Path
import sys,json,math
import sympy as S
B=Path(__file__).resolve().parent
for p in (B.parent/'erk-near-order-p-stage-closure',B.parent/'near_order',B.parent.parent/'near_order'):
 if (p/'near_order.py').exists():sys.path.insert(0,str(p));break
from near_order import Q,fac,trees,weight
from classic7 import make7,ordinary,quad,F
q=S.Rational
v,w,x,y=S.symbols('v w x y')
def eq(a,b=0):
 assert S.cancel(a-b)==0,(a,b)
def symbolic():
 D=15*v*v-10*v+2
 H=lambda a,b:1-2*(a+b)+5*a*b
 J=lambda a,b,c:(10*a*b*c-5*a*b-5*a*c+3*a-5*b*c+3*b+3*c-2)/60
 I=lambda a,b:(-3+5*a+5*b-10*a*b)/60
 z=S.Symbol('z')
 eq(S.integrate(z*(z-v)*(z-w)*(z-y)*(z-1),(z,0,1)),J(v,w,y))
 eq(S.integrate(z*(z-v)*(z-x)*(z-1),(z,0,1)),I(v,x))
 # No division by clock variation in these polynomial identities.
 eq(H(v,w)*(4-6*y-9*v+15*v*y)+120*J(v,w,y)*(1-3*v),(y-1)*(D*w-v))
 eq(H(v,v/D),-2*(3*v-1)*(5*v*v-5*v+1)/D)
 nu=(3*w-1)/(360*v*(w-v));om=(1-3*v)/(360*w*(w-v))
 Z1=(w*(3-5*y)/120-(2-3*y)/180)/(v*(w-v))
 Den=(H(v,x)*J(v,w,y)-H(v,w)*J(v,x,y))/120
 Num=(H(v,w)*Z1/120+J(v,w,y)*nu)*w*(w-v)*(w-x)
 eq(Den,-(x-w)*(y-1)*(5*v*v-5*v+1)/7200)
 eq(Num,w*(x-w)*(y-1)*(15*v*w*w-10*v*w+2*v-w)/(43200*v))
 A43=-w*(15*v*w*w-10*v*w+2*v-w)/(6*v*(5*v*v-5*v+1))
 eq(Num,Den*A43)
 eq(A43.subs(w,v/D),-v*(D-1)/D**3)
 chain=F(2520*v*v*om*A43-1).subs(w,v/D)
 e=-(4*v-1)*(9*v-2)/D;eq(chain,e)
 F2=(21*v*w-7*v-7*w+3)/18
 e2=-(105*v**3-136*v*v+51*v-6)/(18*D)
 eq(F2.subs(w,v/D),e2)
 eq(F2.subs(v,q(1,3)),q(1,27))
 eq(F2.subs(w,v/D).subs(v,q(1,4)),q(1,72))
 eq(F2.subs(w,v/D).subs(v,q(2,9)),q(2,81))
 assert S.rem(S.fraction(F(e2-q(1,90)))[0],5*v*v-5*v+1,v)==0
 # Explicit positive bound on both rational residuals.
 eq((4*v-1)*(9*v-2)-D,7*v*(3*v-1));eq(D,15*(v-q(1,3))**2+q(1,3))
 P=-(105*v**3-136*v*v+51*v-6)-q(18,100)*D
 G=S.Poly(S.expand(P.subs(v,q(1,5)+q(3,50)*z)),z)
 cs=[sum(G.nth(k)*q(math.comb(i,k),math.comb(3,k))for k in range(i+1))for i in range(4)]
 assert cs==[q(73,250),q(153,1250),q(929,25000),q(17,1250)] and all(t>0 for t in cs)
 assert q(1,50)>q(1,100) and q(17,1250)/D.subs(v,q(13,50))>q(1,100)
 # Duplicate-stage-2 chart compatibility and a43 independent of u and duplicate weight.
 xx=(4-9*v)/(3*(2-5*v))
 eq(J(v,w,xx),(D*w-v)/(180*(5*v-2)))
 eq(I(v,xx),-D/(180*(5*v-2)))
 U0=(w*q(1,24)-q(1,60))/(v*(w-v))
 U1=(w*q(1,40)-q(1,90))/(v*(w-v))
 dup=-w*(w-v)*(U1-x*U0)/I(v,x)
 eq(dup.subs({w:v/D,x:xx}),-v*(D-1)/D**3)
 return dict(chain=str(e),second=str(e2),bernstein=list(map(str,cs)))

def exact_fixture(A,b,kind):
 c=A*S.ones(7,1);C=S.diag(*c);z=lambda n:c.applyfunc(lambda s:s**n)
 assert c[-1]==1 and b*A==b*(S.eye(7)-C)
 if kind=='ordinary':
  assert b[1]==0 and all((A*c)[i]==c[i]**2/2 for i in range(7)if i!=1)
 else:
  assert c[5]==c[1] and b[1]==-b[5] and A[5,1]==0 and (A*c)[5]==0 and (A*z(2))[5]==0
  assert all((A*c)[i]==c[i]**2/2 for i in range(7)if i not in (1,5))
 conv=lambda t:Q(int(S.numer(t)),int(S.denom(t)))
 aa=[tuple(conv(A[i,j])for j in range(i))for i in range(7)];bb=[conv(s)for s in b];W=weight(aa,bb)
 for k in range(1,7):
  assert all(fac(t)*W(t)==1 for t in trees(k))
 delta=max(abs(fac(t)*W(t)-1)for t in trees(7))
 V,W0=c[2],c[3];D=15*V*V-10*V+2
 e=5040*(b*A**6*S.ones(7,1))[0]-1;f=140*(b*C*A*A*z(3))[0]-1
 assert W0==V/D
 assert e==-(4*V-1)*(9*V-2)/D
 assert f==(21*V*W0-7*V-7*W0+3)/18
 assert delta>=Q(1,100)
 return dict(kind=kind,clocks=list(map(str,c)),chain=str(e),second_residual=str(f),max_seventh_grade=str(delta),exact_lower_conditions=37,checked_grade7_conditions=48)

def duplicate(V,U,B0):
 D=15*V*V-10*V+2;W=V/D;X=(4-9*V)/(3*(2-5*V));cl=S.Matrix([0,U,V,W,X,U,1]);z=S.Matrix([V,W,X])
 b0=quad([q(0),V,W,X,q(1)]);b=S.Matrix([[b0[0],-B0,*b0[1:4],B0,b0[4]]]);rho=[b[i]*(1-cl[i])for i in (2,3,4)]
 sum0=(W*q(1,24)-q(1,60))/(V*(W-V));sum1=(W*q(1,40)-q(1,90))/(V*(W-V))
 P=F((sum1-X*sum0)/(W-X));Q0=sum0-P;R=(q(1,60)-V/24)/(W*(W-V))
 T=S.zeros(3);T[1,0]=P/rho[1];T[2,0]=Q0/rho[2];T[2,1]=R/rho[2]
 H=1-2*(V+W)+5*V*W
 K=S.Matrix([[V,W,X],[V*V,W*W,X*X],[V**3,W**3,X**3]])
 L=K.inv()*S.Matrix([0,0,H/(120*(1-U))])
 A=S.zeros(7);A[1,0]=U
 for i in range(3):
  for j in range(i):A[i+2,j+2]=T[i,j]
  A[i+2,1]=(cl[i+2]**2/2-sum(T[i,j]*z[j]for j in range(i)))/U
  A[i+2,0]=cl[i+2]-sum(A[i+2,j]for j in range(1,i+2))
 for j in range(3):A[5,j+2]=L[j]/B0
 A[5,0]=U-sum(L)/B0
 for j in range(1,6):A[6,j]=(b[j]*(1-cl[j])-sum(b[i]*A[i,j]for i in range(j+1,6)))/b[6]
 A[6,0]=1-sum(A[6,j]for j in range(1,6))
 return A,b

def existing(rows,b):
 A=S.zeros(7)
 for i,r in enumerate(rows):
  for j,z in enumerate(r):A[i,j]=q(z)
 return A,S.Matrix([[q(z)for z in b]])
def main():
 sy=symbolic();cases=[]
 # Separated classical examples, including both exact-chain clocks.
 for V,U,X,Y in [(q(1,4),q(1,5),q(3,4),q(9,10)),(q(2,9),q(1,5),q(4,5),q(9,10))]:
  T,b,c,bs=make7(V,V/(15*V*V-10*V+2),X,Y);A,b=ordinary(T,b,c,bs,U);cases.append(exact_fixture(A,b,'ordinary'))
 # Repeated-clock classical Butcher family and our prior endpoint-duplicate example.
 s=existing([[],['1/3'],['0','2/3'],['1/12','1/3','-1/12'],['-1/16','9/8','-3/16','-3/8'],['0','9/8','-3/8','-3/4','1/2'],['9/44','-9/11','63/44','18/11','0','-16/11']],['11/120','0','27/40','27/40','-4/15','-4/15','11/120'])
 cases.append(exact_fixture(*s,'ordinary'))
 s=existing([[],['1/3'],['0','2/3'],['1/12','1/3','-1/12'],['7/4','-9','9/4','6'],['-3/64','9/8','-9/64','-27/64','-1/64'],['-65/4','81','9/4','-33','-1','-32']],['11/120','0','27/40','27/40','1/12','-8/15','1/120'])
 cases.append(exact_fixture(*s,'ordinary'))
 for V in (q(1,4),q(2,9)):
  cases.append(exact_fixture(*duplicate(V,q(1,3),q(2,7)),'duplicate'))
 out=dict(symbolic=sy,explicit_lower_bound='1/100',examples=cases,exact_tree_checks=sum(a['exact_lower_conditions']+a['checked_grade7_conditions']for a in cases))
 (B/'p7-gap.json').write_text(json.dumps(out,sort_keys=True,indent=1)+'\n');print('symbolic passed, exact checks',out['exact_tree_checks'])
if __name__=='__main__':main()
