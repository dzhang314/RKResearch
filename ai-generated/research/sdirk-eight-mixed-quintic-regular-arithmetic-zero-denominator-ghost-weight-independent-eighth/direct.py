"""Direct reduced s sections from literal taps, not from either characteristic-zero curve."""
from cells import *
from literal import vectors
from receipts import finish

def fixed(a,b,n,m,p):
 da,db=a.degree(),b.degree()
 if da<0 or db<0 or (da<n and db<m):return 0
 v=int(a.resultant(b));assert da<=n and db<=m
 if da<n:v*=(-1)**((n-da)*m)*pow(int(b.leading_coefficient()),n-da,p)
 if db<m:v*=pow(int(a.leading_coefficient()),m-db,p)
 return v%p
def ip(xs,ys,n,p):
 Z=NP([0,1],p);o=NP([1],p);q=NP([],p)
 for j,v in zip(xs[:n+1],ys[:n+1]):q+=o*((v-int(q(j)))*pow(int(o(j)),-1,p)%p);o*=Z-j
 assert all(int(q(x))==v for x,v in zip(xs,ys));return q

def planes(p,v,u,g):
 A=(2+2*v)%p;B=(3+4*v)%p;iv=lambda z:pow(int(z)%p,-1,p);pr=lambda ls:reduce(lambda a,x:a*x%p,ls,1);x=(1-g)%p;c=(x-g*u)%p;a,b=g*A%p,g*B%p;H=NP([A*B,-A-B-A*B,1+(A+B)*iv(2),-iv(3)],p)*iv(-4*iv(3)+2*(A+B)-2*A*B);L=NP([iv(70),-2*iv(7),9*iv(7),-2,1],p);hA,hB=int(H(A)),int(H(B));xx=[];V0=[];V1=[]
 def powers(values,ns):return pr(pow(e,n,p) for e,n in zip(values,ns))
 for s in range(p):
  q=g*s%p;hs=int(H(s));e2=(s-A)*(s-B);Cs=(s-2+2*v)*(s*s-(6+8*v)*s+(237+380*v)*iv(17))%p
  if len({a,b,q,c,x})!=5 or not hs or not Cs:continue
  l=((B-s)*int(L(a))*iv(hA)+(s-A)*int(L(b))*iv(hB))*iv(B-A)%p;d=(int(L(q))-l*hs)*iv(e2)%p
  if not d:continue
  hd=(g,s-A,s-B,x-a,x-b,c-a,c-b,x-q,c-q,hs,d);ys=[];ns=[];ss0=[];ss1=[]
  for y in range(p):
   q5=g*y%p
   if q5 in (a,b,q,c,x):continue
   W,Q5,H5,jc,ds,hv=vectors(p,v,u,g,s,y,True);assert ds==d and hv==hs;e3=(y-A)*(y-B)*(y-s);gg=hd+(y-A,y-B,y-s,x-q5,c-q5);h=det(W[0],W[1],W[2])*iv(powers(hd,(4,2,2,1,1,1,1,1,1)));ff=det(W[0],W[1],W[3])*iv(powers(gg,(3,1,1,0,0,0,0,0,0,0,0,1,1,1)));fm=det(W[0],W[3],W[4])*iv(powers(gg,(9,3,3,1,1,0,0,1,0,1,0,2,2,2,1)));aa=fixed(h,ff,3,2,p)*iv(powers(hd,(7,6,6,1,1,1,1,1,1,4)))%p;bb=fixed(h,fm,3,2,p)*iv(powers(hd,(8,6,6,1,1,0,0,1,0,2,1)))%p;ys.append(y);ns.append(Q5);ss0.append(aa);ss1.append(bb)
   if len(ys)==21:break
  Qy,P0,P1=[ip(ys,vals,n,p) for vals,n in ((ns,2),(ss0,9),(ss1,18))];aa=fixed(Qy,P0,2,9,p)*iv(d**4*Cs**3)%p;bb=fixed(Qy,P1,2,18,p)*iv(d**6*Cs**4)%p;xx.append(s);V0.append(aa);V1.append(bb)
  if len(xx)==71:break
 assert len(xx)==71;return ip(xx,V0,41,p),ip(xx,V1,68,p)
if __name__=='__main__':cells(planes,vectors);smallcells(planes);finish();print('independent literal scalar ratios and entire 41,68 fourth-clock polynomials at all 48 labeled finite sections',flush=True)
