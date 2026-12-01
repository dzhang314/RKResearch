"""Zero-or-one ordered strict order-eight tableau per supplied exact triple, never a numerical fit."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
import json,sys
from field import Field
from exact_algebra import *
D=Path(__file__).resolve().parent;R=D.parent
sys.path.insert(0,str(R/'sdirk-eight-depth-nine-unequal-ratios-finite-diagonals'));import quartic as q
def leg4(x):return 70*x**4-140*x**3+90*x*x-20*x+1
def leg3(x):return 20*x**3-30*x*x+12*x-1
def div(k,x,y,why):need(not zero(y),why);return x/y
def side(K,g,s,a):
 be=1+2*s-s*s;k=4*s-be*(2-s);j=4*s**3-12*s*s+3*s+2;ss=[K(1),1+s,1+2*s];z=[K(1),be,-be*j/k];X=a/g
 need(all(X!=t for t in ss),'fourth meets own triple')
 # Power-basis Lagrange interpolation in the dimensionless local clock X.
 def interp(vals):
  return [sum((vals[i]*(1,-2,1)[i]*[ss[(i+1)%3]*ss[(i+2)%3],-ss[(i+1)%3]-ss[(i+2)%3],1][p] for i in range(3)),K(0))/(2*s*s)for p in range(3)]
 dc=interp(z);V=(X-1)/be-dc[1]/2-dc[2]*(1+X+(X-1)/be)/3
 U=sum((t*X**(i+1)/(i+1)for i,t in enumerate(dc)),K(0))-ev(K,dc,X)
 z4=div(K,U,V,'nonintegral fourth calibration pole');need(not zero(z4),'zero fourth residual');return [g*t for t in ss]+[a],z+[z4]
def end_data(K,g,u,v):
 need(not zero(g)and u!=v,'strict and unequal opening guards')
 for s in(u,v):
  b=1+2*s-s*s;k=4*s-b*(2-s);j=4*s**3-12*s*s+3*s+2
  need(all(not zero(t)for t in(s,s-1,s-2,b,k,j)),'forbidden opening guard')
 J,rows=q.m.core(g,u,v);need(not zero(J[0]),'nonregular clock cofactor');a,d=J[1]/J[0],J[2]/J[0]
 need(all(zero(x)for x in q.m.raw(g,u,v,a,d)),'clock Segre')
 sg,co,(hf,hr)=q.cical(g,u,v);need(zero(sg),'quartic Segre');need(all(not zero(x)for x in(co[0],co[1],hf,hr)),'nonregular quartic calibration')
 lam=co[1]*hf/(co[0]*hr);B=co[2]/co[1];need(not zero(B*lam),'true quartic coefficient')
 f,z=side(K,g,u,a);rr,zz=side(K,g,v,d);r=[1-x for x in reversed(rr)];zR=[lam*x for x in reversed(zz)]
 Lf,K2=q.cq(g,u,False)[:2];# Same coefficient convention as the published cleared interpolation.
 A=[(p-B*d)/hf for p,d in zip(Lf,K2)]
 need(all(zero(leg4(t)-h*(ev(K,A,t)+B*h))for t,h in zip(f+r,z+zR)),'even Legendre fourth')
 o=q.m.o;E=o.pairs(g,u,a);O=o.pairs(g,v,d)
 def mat(w):return [[o.integral(x if w=='I'else o.N(x,g)if w=='N'else o.C(x),l)for x in E]for l in O]
 Y,T,X=map(mat,'INC');rho=div(K,T[0][1],T[0][0],'middle live three-hop path');sig=T[1][0]/T[0][0]
 c5=div(K,X[1][0]-sig*X[0][0],Y[1][0]-sig*Y[0][0],'middle first clock lost');c6=div(K,X[0][1]-rho*X[0][0],Y[0][1]-rho*Y[0][0],'middle second clock lost')
 return f,z,r,zR,[c5,c6],A,B
def odd(K,c,z):
 L=[[K(1),t,t*t,t**3,h,t*h]for t,h in zip(c,z)]
 w,_=solve(K,L,[leg3(t)/h for t,h in zip(c,z)],6,'odd Legendre eight-site fit',True)
 return w[:4],w[4:]
def atclock(K,a,c,z,A,B,d,f):
 U=[leg4(a),-ev(K,A,a),-B];V=[leg3(a),-ev(K,d,a),-ev(K,f,a)];h=gcd(K,U,V)
 for k,t in enumerate(c):
  if t==a:h=remove(K,h,z[k])
 return h
def repeat(K,g,prefix,z0,a,h):
 need(len(h)==3 and h[-1]==1,'middle common quadratic')
 m=monoms(3);L=[row(m,t,z)for t,z in zip(prefix,z0)]
 # Every grade-three monomial contains at most one Z; matching 1 in K[Z]/h is two actual conditions.
 L.extend([[a**i if j==k else K(0)for i,j in m]for k in range(2)])
 f,_=solve(K,L,[K(0)]*4+[K(1),K(0)],6,'middle unlabelled input',True);m2=monoms(2)
 r,_=solve(K,[row(m2,x,z)for x,z in zip(prefix,z0)],[-prim(K,m,f,x)/z for x,z in zip(prefix,z0)],4,'middle primitive correction',True)
 P=prim(K,m,f,a);R0=P-g;R1=K(0);R2=K(0)
 for (i,j),q0 in zip(m2,r):
  if j:R2+=q0*a**i
  else:R1+=q0*a**i
 R0-=R2*h[0];R1-=R2*h[1];z5=div(K,-R0,R1,'middle linear labelling rank');z6=-h[1]-z5
 need(z5!=z6 and zero(ev(K,h,z5))and zero(ev(K,h,z6))and not zero(R0+R1*z6),'middle labelling double or wrong root')
 return [z5,z6]
def prefix(K,g,c,z):
 n=len(c);expected=[0,1,2,2,3,3,4,4,5,6];need(n==10 and len(z)==10 and all(not zero(h)for h in z),'ten live defects')
 E=[];Y=[];M6=[];ss=[]
 for j,grade in enumerate(expected):
  m=monoms(grade);T=[row(m,x,h)for x,h in zip(c,z)];a,_=solve(K,T[:j+1],[K(0)]*j+[K(1)],len(m),'graded pivot '+str(j+1));v=[dot(K,t,a)for t in T];P=[prim(K,m,a,x)for x in c]
  m0=monoms(grade-1);rows=[row(m0,x,h)for x,h in zip(c,z)];A0=[r for r in rows[:j+1]]
  b0=[((g if k==j else K(0))-P[k])/z[k]for k in range(j+1)];x,piv=solve(K,A0,b0,len(m0),'triangular primitive at '+str(j+1))
  # Test evaluated uniqueness instead of assuming raw monomial independence at grades >=4.
  if A0:
   rank=len(solve(K,rows,[K(0)]*n,len(m0),'lower-grade rank')[1]);need(rank==len(piv),'lower-grade prefix injectivity')
  E.append(v);Y.append([t+h*dot(K,r,x)for t,h,r in zip(P,z,rows)])
  M6.append(m);ss.append(a)
 Erow=list(zip(*E));Yrow=list(zip(*Y));A=[solve(K,E,list(y),n,'full tap basis',True)[0]for y in Yrow]
 need(all(zero(A[i][j])for i in range(n)for j in range(i+1,n))and all(A[i][i]==g for i in range(n)),'triangular common diagonal');need(all(not zero(A[i][i-1])for i in range(1,n)),'all consecutive taps')
 bv=[sum((w/(a+1)for(a,b),w in zip(m,ap)if not b),K(0))for m,ap in zip(M6,ss)];b=solve(K,E,bv,n,'full weight basis',True)[0];need(all(not zero(s)for s in b),'all ten original weights')
 need(all(sum(r,K(0))==x and 2*(dot(K,r,c)-x*x/2)==g*g*h for r,x,h in zip(A,c,z)),'true clocks and defects')
 rooted(K,A,b);return A,b
def recover(K,g,u,v):
 c,z,r,k,mid,A,B=end_data(K,g,u,v);outer=c+r;zz=z+k
 need(all(outer[i]!=outer[j]or zz[i]!=zz[j]for i in range(8)for j in range(i)),'eight distinct outer pairs')
 d,f=odd(K,outer,zz);ms=[]
 if mid[0]!=mid[1]:
  for a in mid:
   h=atclock(K,a,outer,zz,A,B,d,f);need(len(h)==2,'simple remaining middle root');ms.append(-h[0]/h[1])
 else:ms=repeat(K,g,c,z,mid[0],atclock(K,mid[0],outer,zz,A,B,d,f))
 cc=c+mid+r;hh=z+ms+k;need(all(not zero(h)and zero(leg4(x)-h*(ev(K,A,x)+B*h))and zero(leg3(x)-h*(ev(K,d,x)+ev(K,f,x)*h))for x,h in zip(cc,hh)),'ten complete-intersection pairs')
 AA,bb=prefix(K,g,cc,hh);return AA,bb,cc,hh
def main(argv):
 data=json.loads(Path(argv[1]).read_text());K=Field(data.get('field',[0,1]));g,u,v=[K(data[t])for t in('gamma','u','v')]
 try:
  A,b,c,z=recover(K,g,u,v);enc=lambda x:x.encode();print(json.dumps({'status':'verified','A':[list(map(enc,r))for r in A],'b':list(map(enc,b)),'c':list(map(enc,c)),'z':list(map(enc,z))},separators=(',',':')))
 except Reject as e:print(json.dumps({'status':'empty','reason':str(e)},separators=(',',':')))
if __name__=='__main__':main(sys.argv)
