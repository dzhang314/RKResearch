"""Two exact scalar continuations of the three-family virtual order-five head."""
from fractions import Fraction as Q
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'erk12-beta-signed-family-pole'))
from pole import I,D,mid,mag,add,mul,ev

def prod(vals,start=1):
 x=start
 for v in vals:x=x*v
 return x

def pp(rs,x):return prod(x-y for y in rs)
def nod(rs):
 q=[1]
 for t in rs:q=mul(q,[-t,1])
 return q
def l1(A):return sum(a*Q(1,(i+1)*(i+2)) for i,a in enumerate(A))
def dot(v,w):return sum(a*b for a,b in zip(v,w,strict=True))
def pw(x,j):return prod([x]*j,x*0+1)
def T(j,x):return sum(pw(x,i)for i in range(j+1))*Q(1,(j+1)*(j+2))-pw(x,j+1)*Q(1,j+2)
def delta(x):return (1-x)*(1-x)/3
def sign(a):
 if isinstance(a,D):return a.v.sign()
 if isinstance(a,I):return a.sign()
 return a!=0

def sol(M,v):
 """Explicit interval-safe chronological full-system solve."""
 n=len(v);A=[list(a)+[b] for a,b in zip(M,v,strict=True)]
 assert len(A)==n and all(len(a)==n+1 for a in A)
 for j in range(n):
  i=next((i for i in range(j,n)if sign(A[i][j])),None)
  assert i is not None,('missing full pivot',j,n)
  A[j],A[i]=A[i],A[j]
  q=A[j][j];A[j]=[a/q for a in A[j]]
  for k in range(j+1,n):
   q=A[k][j];A[k]=[a-q*b for a,b in zip(A[k],A[j],strict=True)]
 x=[0]*n
 for j in range(n-1,-1,-1):x[j]=A[j][-1]-sum(A[j][k]*x[k]for k in range(j+1,n))
 return x
def polyfit(x,y):
 return sol([[pw(t,j)for j in range(len(x))]for t in x],y)
def interp(a,b,fa,fb):
 m=(fb-fa)/(b-a)
 return [fa-m*a,m]

def gate(d,k,details=False):
 c0=lambda v: d*0+Q(v)
 O=c0(1)
 c=[c0(v)for v in ('0','11/20','27/100','1/12','21/50','67/100','18/25')]+[d]+[c0(v)for v in ('4/5','22/25','1')]
 z3,w,d,a,b,one=c[5:]
 S=[l1(nod(c[:i]+c[i+1:]))for i in range(len(c))]
 p=[S[i]/pp(c[:i]+c[i+1:],x)for i,x in enumerate(c)]
 # R is a true scalar degree-7 annihilator; its numerator has degree two.
 kap=delta(b)*S[9]/(b-1)
 r=[kap*(x-1)*(1+k*(x-b))/y for x,y in zip(c,S,strict=True)]
 wa=(delta(a)-r[8])/(1-b)
 ta=[wa,T(0,a)-wa]
 u_b=(T(0,b)-T(2,b))/r[9]
 u_a=(dot([b*b,O],ta)-T(2,a))/r[8]
 U=interp(b,a,u_b,u_a)
 PA=wa*r[9]/r[8]
 P=interp(b,a,0,PA)
 def target(j):
  x=c[j];rho=r[j]
  return [T(0,x),T(1,x)+rho,T(2,x)+rho*ev(U,x),rho*ev(P,x)]
 td=sol([[pw(x,j)for x in c[8:]]for j in range(3)],target(7)[:3])
 g0=dot(r[8:],td)-target(7)[3]
 red=[[pw(x,j)for x in c[7:]]for j in range(3)]+[r[7:]]
 h3=[[pw(x,3)for x in c[7:]],[x*u for x,u in zip(c[7:],r[7:],strict=True)]]
 ts=[sol(red,target(j))for j in (5,6)]
 nu=sol(red,[-O,-w,-w*w,-r[6]])
 vv=[pw(w,3)+dot(h3[0],nu),r[6]*w+dot(h3[1],nu)]
 rd=[dot([pw(x,3)for x in c[8:]],td),dot([x*u for x,u in zip(c[8:],r[8:],strict=True)],td)]
 ra=[dot([pw(x,3)for x in c[9:]],ta),dot([x*u for x,u in zip(c[9:],r[9:],strict=True)],ta)]
 mm=[[dot(row,ts[0]),dot(row,ts[1]),rd[j],ra[j],(T(0,b) if j==0 else 0),0]for j,row in enumerate(h3)]
 q0=nod(c[:5]);WX=[p[i]*ev(q0,c[i])for i in range(5,11)]
 T4=[O/20]*4+[-O/5]
 qp=l1(mul(q0,T4))
 dif=[qp-dot(mm[0],WX),-dot(mm[1],WX)]
 g1=dif[0]*vv[1]-dif[1]*vv[0]
 if not details:return [g0,g1]
 G=[target(j)for j in range(11)]
 six=[[pw(x,j)for x in c[5:]]for j in range(3)]+[r[5:],
                 [pw(x,3)for x in c[5:]],[u*x for x,u in zip(c[5:],r[5:],strict=True)]]
 return dict(g=[g0,g1],c=c,p=p,r=r,U=U,P=P,G=G,
             late=[ta,td],red=red,six=six,nu=nu,vv=vv,dif=dif,WX=WX,q0=q0)

CENTER=list(map(Q,[
 "0.4343368386787570578342317154085479659092551821223821927143147106410605929926530225643851358005809130487803306188",
 "13.42319861244890681299200059819530189501697542258016766731332646459508772284051940267331887373866361802351506348"]))
RADIUS=Q(1,1<<205)

def contract():
 B=[I(b-RADIUS,b+RADIUS)for b in CENTER]
 deriv=lambda X:[D(u,[int(i==j)for j in range(2)])for i,u in enumerate(X)]
 cc=gate(*deriv(CENTER))
 bb=gate(*deriv(B))
 a,b=[mid(u)for u in cc[0].g]
 c,d=[mid(u)for u in cc[1].g]
 den=a*d-b*c;assert den
 M=[[d/den,-b/den],[-c/den,a/den]]
 shift=max(mag(dot(row,[a.v for a in cc]))for row in M)
 diff=max(sum(mag(int(i==j)-dot(row,[v.g[j]for v in bb]))for j in range(2))for i,row in enumerate(M))
 assert shift<RADIUS/(1<<95) and diff<Q(1,1<<140)
 G=gate(*B,details=True)
 assert all(w.sign()for w in G['p'])
 assert all((u-v).sign()for i,u in enumerate([I(Q(3,20))]+G['c'])for v in ([I(Q(3,20))]+G['c'])[i+1:])
 assert G['vv'][0].sign()
 # These two inverse solves certify the full receiver pivots on the box.
 sol(G['red'],[1,1,1,1]);sol(G['six'],[1]*6)
 print('Rational contraction: center shift/radius < 2^-95, derivative norm < 2^-140; live weights and 4/6 receiver pivots.')
 return B,G
