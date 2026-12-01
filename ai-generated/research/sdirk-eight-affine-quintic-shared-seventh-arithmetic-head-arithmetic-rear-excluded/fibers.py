from ingress import *
from functools import reduce
lane=sys.argv[1]
samples=[]
def resultant(a,b):
 if not b.degree():return b[0]**a.degree()
 if b.is_zero():return a[0]*0
 q=a%b
 return (-1)**(a.degree()*b.degree())*b.leading_coefficient()**(a.degree()-q.degree())*resultant(b,q)
def gate(K,W,g,r,a,b,s,y,v,nB,hh,G0=None,F0=None):
 U=W.gen();x=1-g;c=x-g*U;d=x-2*g*U;k=1+2*U-U*U;AH=-2+U+4*U**2-U**3;AJ=2+3*U-12*U**2+4*U**3;H=W([hh[i]/g**i for i in range(5)])
 def I(f,j=0):return sum((z/(i+j+1) for i,z in enumerate(f.coeffs())),K(0))
 m=I(H);hr=H(r);assert not m.is_zero() and not hr.is_zero() and m==nB
 def J(f,j=0):return hr*I(f,j)-m*r**j*f(r)
 assert all(J(H,i).is_zero() for i in range(4))
 N=prod((U-g*z for z in (a,b,s,y,v)),start=W.one());E=N*(U-x);j0,j1,j2,j3=[J(E,i) for i in range(4)];m4,m5=J(H,4),J(H,5);q0=j2-(c+d)*j1+c*d*j0;q1=j3-(c+d)*j2+c*d*j1
 P=m4-H[4]*q0;T=(E[5]-c-d)*m4+m5-H[3]*q0-H[4]*q1
 phi,rest=divmod(AH*H(d)+2*AJ*H(c)-k*AJ*H(x),U*U);assert rest.is_zero() and phi.degree()==5 and phi[5]==-8*g**4*H[4]
 Y=(1-r)/g;p0=2*U*U*(U-1);p1=-2*U*(U-2)*(2*U-1);p2=(U-2)*(U-1)**2;G=3*p0*(Y-1)+p1*(3*Y*Y/2-3*Y)+p2*(Y**3-3*Y**2)
 if G0 is not None:assert G0.monic()==G.monic() and F0.monic()==phi.monic()
 D=G.gcd(phi);d1=D.gcd(P).degree();d2=D.gcd(T).degree();assert D.gcd(P).gcd(T)==1
 diag=phi.gcd(P).gcd(T).degree();prime=int(K.characteristic());fld=K.degree()
 if D.degree()==0:
  b0,ba,bb=phi.xgcd(G);assert b0==1 and ba*phi+bb*G==b0;w=resultant(phi,G)
 else:
  assert D.degree()==1;u=-D[0]/D[1];assert d1==0 and d2==0 and not P(u).is_zero() and not T(u).is_zero();w=P(u)*T(u)*phi[5]
 ww=int(w.norm());assert ww%prime;samples.append((fld,D.degree(),d1,d2,diag,prime,ww))
 return D.degree()
def head(K,W,g,r,a,b,s,y,t,D,RA,RT,DL,nB,hh):
 from literal_sixth import literal_sixth
 v=literal_sixth(K,W,g,r,a,b,s,y,t,D,RA,RT,DL,nB,hh);return gate(K,W,g,r,a,b,s,y,v,nB,hh)
if __name__=='__main__':
 ingress(lane,head,gate)
 assert len(samples)=={'J':14,'D':6,'R':5}[lane] and all(n[1]==int(lane=='R') for n in samples)
 print(json.dumps(sorted(samples),separators=(',',':')))
