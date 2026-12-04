"""Compare the exact Lean scalar model with the independent fraction-free
candidate on two entire reduced diagonal algebras at each of three primes.
The hop pencil entries used here are parsed from the original Lean data."""
from pathlib import Path
from contextlib import redirect_stdout
from io import StringIO
import ast,sys,os,re
R=Path(os.environ.get('RK_RESEARCH_DIR',Path(__file__).resolve().parent.parent))
L=Path(os.environ.get('RK_RATIO_LEAN',R.parent/'lean/RKCert/ReviewedNative'))
sys.path.insert(0,str(R/'sdirk-eight-single-vertical-fifth-site-native'))
from factor import m

def hop_cells(u):
 src=(L/('SDIRK8SinglePaid'+('One' if u==1 else 'Two')+'Data.lean')).read_text()
 def entry(row,mark):
  desc='.hop,'+row+',false,'+mark+' => '
  ln=next(q.split(desc)[1]for q in src.splitlines() if desc in q)
  return ast.literal_eval(ln.replace('.atom ',''))
 return [entry(row,mark)for row,mark in [('false','false'),('true','false'),('true','true')]]

def scalar_model(g,t,a,x,r,w,S):
 """S(den,num) is num/den. Formula order matches reconstructed/solvedMatrix."""
 v=S(g,t);beta=1+2*v-v*v;pp=3*v-2;k=4*v-beta*(2-v);adj=S(k,2*t*pp)
 h=a-g;y=x-g
 first=2*t-h;second=8*t-adj-2*h
 d=first*(4*h-2*beta*(2*g-2*t+adj))-second*(2*h-beta*(2*g-t))
 F=lambda z:z*(beta*g**2-g**2-2*g*z+z**2)
 m31=S(t*d,-second*F(h));m32=S(t*d,first*F(h))
 au=2*((1+beta)*y-beta*g);av=-3*beta
 bu=r*(k*y-pp*t)+w*k*(x-a);bv=r*(pp-2*k)
 det=au*bv-av*bu;J=w*(x-a)*pp*(y-t)*y
 U=S(det,F(y)*bv-av*J);V=S(det,au*J-bu*F(y))
 H=g**3*(pp*(h-t)*h-k*(t*m31+2*t*m32))
 Z=g**3*(pp*(V-t*U)-k*(2*V-y*U))
 b3=S(H,Z);b2=S(2*t**2,V-t*U-h*(h-t)*b3);b1=S(t,U-2*t*b2-h*b3)
 return [[],[t],[2*t-adj,adj],[h-m31-m32,m31,m32],[y-b1-b2-b3,b1,b2,b3]]

def check(u,p):
 Q=[];nums=[];old=m.cramer
 def watch(A,B):
  ans=old(A,B);Q.append(ans[1]);return ans
 m.cramer=watch
 try:
  with redirect_stdout(StringIO()):v,a,x,_=m.phase(u,p,lambda vals,*_:nums.extend(vals))
 finally:m.cramer=old
 F=m.Fr;D=m.D;g=F([0,1]);t=g*v
 def eq(left,right):
  l,r=F(left),F(right);assert l.d.gcd(D)==r.d.gcd(D)==1 and (l.n*r.d-r.n*l.d)%D==0
 def poly(z,c):
  y=F(0)
  for n in reversed(c):y=n+z*y
  return y
 def cell(P):return poly(v,[poly(g,c)for c in P])
 w,s0,s1=map(cell,hop_cells(u));r=-(s0+a*s1)
 N=scalar_model(g,t,a,x,r,w,m.solve)
 vv=1+2*v-v*v;adj=m.solve(4*v-vv*(2-v),2*t*(3*v-2))
 reference=[[],[t],[2*t-adj,adj],*Q]
 for i in range(5):
  for j in range(5):
   eq(N[i][j] if j<i else 0,reference[i][j] if j<i else 0)
 c=[g,g+t,g+2*t,a,x];one=[F(1)]*5
 def strict(v):return [sum((l*z for l,z in zip(row,v)),F(0))for row in N]
 def full(v):return [z+g*a for z,a in zip(strict(v),v)]
 def mark(v):return [l*z for l,z in zip(c,v)]
 def comm(v):return [a-b-y for a,b,y in zip(mark(full(v)),full(mark(v)),full(full(v)))]
 M=[comm(k)for k in (one,c,mark(c),strict(strict(one)))]+[[(2*a-b)**2 for a,b in zip(full(c),mark(c))]]
 ans=m.determinant(list(map(list,zip(*M))))
 n,C,_,E,d,_=m.grade(g,v,c,reference)
 archive=[E(k)for k in(one,c,C(c),n(n(one)))]+[[z*z for z in d]]
 dd=m.determinant(list(map(list,zip(*archive))))
 assert dd.n==nums[19] and dd.n.gcd(D)==1
 eq(ans,4*dd)
 for i in range(5):
  for j in range(5):eq(M[j][i],(4 if j==4 else 1)*archive[j][i])
 print('phase',u,'prime',p,'entire fibre degree',D.degree(),'all 25 strict entries, all 25 square-matrix entries, determinant = 4 × protected projective factor 19 / its denominator')
if __name__=='__main__':
 for p in (1009,1013,1033):
  for u in (1,2):check(u,p)
