from original import *
def getdata(complete=True):
 U,A,B,qh,xx,c,d,J,H,k,fc,L,hA,hB,rn,rd=building(complete);q0,q1=co(qh(x),0,0),co(qh(x),0,1);pole=hom(L(x),0,-q0,q1,4);LA,LB=L(g*hA),L(g*hB);PM=div(pole,can(LA*LB));assert PM.degrees()[1]==12
 iZ=div(L(x)-L(s),x-s);Z=lambda t:sub(iZ,0,t)
 gap=div(can(Z(c)*qh(xx)-k*Z(xx)*qh(c)),u);mx=gap.degrees()[3];m=hom(gap,3,xx-s,2*g,mx)
 while not (m%g):m=div(m,g)
 m=can(m)%L(s);cols=[];z=m
 for i in range(4):cols.append([co(z,2,j) for j in range(4)]);z=can(s*z)%L(s)
 mu=det(cols);assert mu.degrees()[1]==36
 print('genuine exceptional d=Gaussian equation and original norm',gap.degrees(),m.degrees(),mu.degrees(),flush=True)
 return U,A,B,[('g',g),('Qterminal',qh(xx)),('LA',LA),('LB',LB),('Gauss pole middle',PM)],mu,L(d),(fc,rn,rd,d,J,H,k)
def times(a,b):return (a[0]*b[0]+a[1]*b[1]/2,a[0]*b[1]+a[1]*b[0])
def scalar_monic(a):
 k=max(x.degree() for x in a);c,d=[z[k] for z in a];dd=c*c-d*d/2;return times(a,(c/dd,-d/dd))
def quot(a,b):
 bc=(b[0],-b[1]);norm=b[0]*b[0]-b[1]*b[1]/2;N=times(a,bc);j0,r0=divmod(N[0],norm);j1,r1=divmod(N[1],norm)
 if r0 or r1:return None
 assert times((j0,j1),b)==a;return j0,j1
def deg(a):return max(j.degree() for j in a)
def projected():
 U,A,B,guard,mu,bad,_=getdata();alpha=ress(U,A,'first complete diagonal');assert deg(alpha)==1140;rem=scalar_monic(alpha)
 for (nm,Gg),expected in zip([*guard,('exceptional Gaussian eighth',mu)],(44,8,8,8,23,4)):
  z=scalar_monic(pair(Gg));n=0
  while (rr:=quot(rem,z)) is not None:rem=rr;n+=1
  assert n==expected;print('original factor division',nm,deg(z),n,'remaining',deg(rem),flush=True)
 assert deg(rem)==572;print('true residual degree',deg(rem),flush=True);return U,A,B,rem,mu,bad
if __name__=='__main__':projected()
