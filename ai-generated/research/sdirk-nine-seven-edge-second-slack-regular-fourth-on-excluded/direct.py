"""Two independent complete proof-place controls using integer linear algebra, no flint."""
from fractions import Fraction as F
from pathlib import Path
from math import comb
import json
data=json.loads((Path(__file__).resolve().parent.parent/'sdirk-nine-seven-edge-ordinary-second-slack-regular-candidates/candidate-data.json').read_text())
def test(p,q,z,m):
 inv=lambda x:pow(x%p,-1,p);t=2*q%p;c=3*q%p;a=4*q%p;B=(1+m)%p;T=(2+7*q)%p
 def read(s):
  f=F(s);return f.numerator*inv(f.denominator)%p
 def case(k):
  return sum(pow(z,j,p)*sum(read(v)*pow(q,i,p)for i,v in enumerate(r))for j,r in enumerate(data[k]))%p
 assert not sum(x*pow(q,i,p)for i,x in enumerate(data['D']))%p and not case('cubic')and not (m*case('shape_m')+case('shape_const'))%p
 def mu(n,j):
  f=[comb(j,k)*(-1)**(j-k)%p for k in range(j+1)]
  for _ in range(n):f=[(u-v)%p for u,v in zip([0]+[k*inv(i+1)for i,k in enumerate(f)],f+[0])]
  return sum(v*pow(T,j,p)*inv(j+1)for j,v in enumerate(f))%p
 def rref(A,R):
  rows=[r[:]+b[:]for r,b in zip(A,R)];n=len(A)
  for j in range(n):
   k=next(k for k in range(j,n)if rows[k][j]%p);rows[k],rows[j]=rows[j],rows[k];h=inv(rows[j][j]);rows[j]=[v*h%p for v in rows[j]]
   for i in range(n):
    if i!=j:
     t0=rows[i][j];rows[i]=[(x-t0*y)%p for x,y in zip(rows[i],rows[j])]
  return [r[n:]for r in rows]
 S=[[1,0]]
 for i in range(5):
  A,Bb=S[-1];S.append([(-m*Bb)%p,(A+2*Bb)%p])
 ell=((5+m)*t-4*(1+m))%p;yt=2*t*(t*t-2*t+m)*inv(ell)%p;d2=((1+2*t-t*t)*inv(2)+yt)%p
 ds=[inv(2),B*inv(2),B*inv(2),d2,d2]
 def cols(i,j):return [h*pow(w,j,p)%p for h,w in zip([int(i==0),*S[i],pow(t,i,p),pow(z,i,p)],ds)]
 R=[cols(j,0)+[pow(c,j,p),0]for j in range(5)]+[cols(j,1)+[0,pow(c,j,p)]for j in range(2)]
 w=[v[0]for v in rref(R,[[mu(4,j)]for j in range(5)]+[[0],[0]])];d3=w[6]*inv(w[5])%p
 modes=[(i,0)for i in range(5)]+[(i,1)for i in range(3)]+[(0,2)]
 A=[cols(i,j)+[pow(c,i,p)*pow(d3,j,p)%p,0 if j else (mu(3,i+1)-a*mu(3,i))%p]for i,j in modes]
 mat=rref(A[:7],[[int(i==j)for j in range(7)]for i in range(7)])
 fit=[[-sum(a*b for a,b in zip(A[k],col))%p for col in zip(*mat)]for k in (7,8)]
 def plus(a,b):return trim([((a[i]if i<len(a)else 0)+(b[i]if i<len(b)else 0))%p for i in range(max(len(a),len(b)))])
 def trim(a):
  while a and a[-1]%p==0:a.pop()
  return a
 def times(a,b):
  s=[]
  for i,v in enumerate(a):s=plus(s,[0]*i+[v*t for t in b])
  return s
 def div(a,b):
  a=a[:];s=[]
  while len(a)>=len(b):
   h=a[-1]*inv(b[-1])%p;k=len(a)-len(b);s=plus(s,[0]*k+[h]);a=plus(a,[0]*k+[-h*x for x in b])
  return s,a
 def gcd(a,b):
  while b:a,b=b,div(a,b)[1]
  return [x*inv(a[-1])%p for x in a]
 hor=lambda a,x:sum(v*pow(x,i,p)for i,v in enumerate(a))%p
 aa=fit[0][5:]+[1];bb=fit[0][:5];assert len(gcd(aa,bb))==1
 P=plus(plus(times(bb,bb),[-v for v in times(times(aa,bb),fit[1][5:])]),times(times(aa,aa),fit[1][:5]))
 E=[1]
 for v in [[0,1],[m,-2,1],[-t,1],[-z,1],[-c,1]]:E=times(E,v)
 assert gcd(E,[i*x%p for i,x in enumerate(E)][1:])==[1]
 Q,r=div(P,E);assert len(P)==9 and not r and gcd(E,Q)==[1] and len(Q)==3
 roots=[x for x in range(p) if not hor(Q,x)];assert len(roots)==2;out=[]
 print('complete place',p,q,z,m,'degree 8/6/2 leading',P[-1],E[-1],Q[-1],'two remaining roots',roots)
 for x in roots:
  y=-hor(bb,x)*inv(hor(aa,x))%p;phi=[pow(x,i,p)*pow(y,j,p)%p for i,j in modes];co=[sum(b*c0 for b,c0 in zip(row,phi))%p for row in mat]
  assert [sum(v*t0 for v,t0 in zip(r,co))%p for r in A]==phi
  wt=[-n*inv(co[6])%p for n in co[:6]]+[inv(co[6])];s0=((2-a)*wt[1]-wt[2])*inv(a*a-2*a+m)%p;s1=(wt[1]+a*s0)%p;assert ((2-a)*s1-m*s0)%p==wt[2]
  wr=[wt[0]*inv(-a)%p,s0,wt[3]*inv(t-a)%p,wt[4]*inv(z-a)%p,wt[5]*inv(c-a)%p,wt[6]*inv(x-a)%p];dd=[inv(2),B*inv(2)%p,d2,d2,d3,y]
  w4=(mu(3,0)-sum(wr))%p;d1=sum(k*i for k,i in zip(wr,dd))%p;d_sq=sum(k*i*i for k,i in zip(wr,dd))%p;v=(d1*d1+w4*d_sq)%p;assert v
  print('off clock/defect',x,y,'on4 weight/undivided square',w4,v);out.append((p,q,z,m,Q,roots,x,y,wr,dd,w4,v))
 return out
if __name__=='__main__':test(1039,284,21,718);test(1163,598,561,1065)
