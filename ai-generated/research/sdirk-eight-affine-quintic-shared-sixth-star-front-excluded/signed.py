from ingress import star
from functools import reduce
from sys import argv
def det(a,b):return a[0]*b[1]-a[1]*b[0]
def resultant(a,b):
 if b.is_zero():return a[0]*0
 if b.degree()==0:return b[0]**a.degree()
 r=a%b
 if r.is_zero():return a[0]*0
 return (-1)**(a.degree()*b.degree())*b.leading_coefficient()**(a.degree()-r.degree())*resultant(b,r)

def cut(lab,K,W,g,r,H,E2,Q2):
 U=W.gen(); x=1-g; cs=list(H.coeffs()); h3,h4=H[3],H[4]
 D=E2*Q2*(U-x)
 assert D.degree()==5 and D[5]==1
 beta=sum((cs[i]/(i+1) for i in range(5)),K(0));Hr=H(r)
 ms=[sum((cs[i]/(i+j+1) for i in range(5)),K(0))-beta*r**j for j in (4,5)]
 rows=[]
 for phase in ('star','arith'):
  if phase=='star':
   k=2-U**2;c=x-g*(1+U);d=x-g*(1-U)
   raw=(1-U)*H(c)-(1+U)*H(d)+2*U*k*H(x)
   pad=U*(1-U**2);dg=2;top=2*g**4*h4
  else:
   c,d=x-g*U,x-2*g*U;k=1+2*U-U*U
   J=2+3*U-12*U**2+4*U**3;Z=-2+U+4*U**2-U**3
   raw=Z*H(d)+2*J*H(c)-k*J*H(x);pad=U**2;dg=5;top=-8*g**4*h4
  phi,rem=divmod(raw,pad);assert rem.is_zero() and phi.degree()==dg and phi[dg]==top and top!=0
  E=[W(0) for _ in range(8)]
  for i in range(6):
   for j,v in enumerate((c*d,-c-d,W(1))):E[i+j]+=D[i]*v
  at=sum((v*r**i for i,v in enumerate(E)),W(0))
  Is=[sum((v/(i+j+1) for i,v in enumerate(E)),W(0)) for j in range(3)]
  def coeff(I,m4,m5):
   j0,j1,j2=I
   return ((h4*j0,m4-h4*j1),(-m4+h3*j0+h4*j1,E[6]*m4+m5-h3*j1-h4*j2))
  srows=coeff([Hr*Is[j]-beta*r**j*at for j in range(3)],Hr*ms[0],Hr*ms[1])
  vs=coeff(Is,*ms);rr=(W(1),W(-r))
  xi=Hr*det(*vs)-beta*at*(h4*det(rr,vs[1])+(h3+h4*r)*det(vs[0],rr))
  assert det(*srows)==Hr*xi
  cmp=phi.gcd(xi)
  assert cmp==1 and xi.degree()==4
  B,A,C=phi.xgcd(xi);assert B==1 and A*phi+C*xi==B
  w=resultant(phi,xi);n=int(w.norm());assert 0<n<1009
  rows.append((phase,phi.degree(),xi.degree(),n))
 print(lab,K.degree(),'marked continued unit',Hr!=0,'rear/degree/xidegree/resultant-norm',rows,flush=True)
 return rows
