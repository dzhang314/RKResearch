"""Literal p=97 finite clock/weight reconstruction, then 35 physical crossing unknowns at six T for the two original quintics."""
from importlib.machinery import SourceFileLoader
from pathlib import Path
from itertools import product
from math import factorial,comb,prod
from functools import lru_cache
import json
R=Path(__file__).resolve().parent;raw=SourceFileLoader('words',str(R.parent/'sdirk-eight-ten-stage-depth-seven-finite-real-diagonals/direct.py')).load_module();receipt=json.loads((R/'proof-place.json').read_text());p,g=97,35;inv=lambda x:pow(int(x)%p,-1,p)
def solve(A,b):
 n=len(b);M=[[x%p for x in row]+[v%p] for row,v in zip(A,b)]
 for i in range(n):
  k=next((k for k in range(i,n) if M[k][i]),None)
  if k==None:raise ValueError('singular')
  M[i],M[k]=M[k],M[i];z=inv(M[i][i]);M[i]=[y*z%p for y in M[i]]
  for j in range(n):
   if j!=i and M[j][i]:a=M[j][i];M[j]=[(u-a*v)%p for u,v in zip(M[j],M[i])]
 return [r[-1] for r in M]
@lru_cache(None)
def marked(m):
 z=0
 for f in product([0,1],repeat=len(m)):
  A=list('AAAAAAA');u=1
  for flag,(k,c) in zip(f,m):A[k]='I' if flag else 'C';u*=(-c if flag else 1)
  z+=u*raw.hor(raw.raw(''.join(A)),g)
 return z%p
L=marked(());assert L
def cov(c,l,r):
 a=tuple((j+1,c[j]) for j in l);b=tuple((j,c[j]) for j in r);return (L*marked(a+b)-marked(a)*marked(b))%p
def earlyclocks():
 out=[]
 for x in range(p):
  t=(x-g)%p;b=(g*g+2*g*t-t*t)%p
  if not t or ((3*t-2*g)*g*g*marked(((1,x),))-(4*t*g*g-b*(2*g-t))*L)%p:continue
  cs=[x,(2*x-g)%p,0,0];sz=[]
  for i in [2,3]:sz.append([q for q in range(p) if (cs.__setitem__(i,q) is None and cov(cs,[0],[i])==0)])
  for a,b in product(*sz):
   cs[2:]=[a,b]
   if not any(cov(cs,l,r) for l,r in [([1],[3]),([0],[2,3]),([0,1],[3])]):out.append([g,*cs])
 assert out==[receipt['cl']];return out[0]
def mulv(M,v):return [sum(a*b for a,b in zip(r,v))%p for r in M]
O=[1]*5
def mul(a,b):
 z=[0]*(len(a)+len(b)-1)
 for i,v in enumerate(a):
  for j,w in enumerate(b):z[i+j]=(z[i+j]+v*w)%p
 return z
def cr(q,x):return sum(k*pow(x,j,p) for j,k in enumerate(q))%p
def powp(a,k):
 r=[1]
 for _ in range(k):r=mul(r,a)
 return r
def integral(a):return sum(v*inv(i+1) for i,v in enumerate(a))%p
def measure(cs):
 B=[];M=[[0]*5 for _ in range(5)]
 for j in range(5):
  n=7-j;k=j+1
  moments=[sum((-g)**(n-r)*comb(n,r)*(40320*factorial(i)//factorial(i+r+1)) for r in range(n+1))%p for i in range(k)]
  w=solve([[pow(c,i,p) for c in cs[:k]] for i in range(k)],moments);assert w[j]
  if j:
   for i in range(j):M[j][i]=(B[-1][i]-sum(w[z]*M[z][i] for z in range(i+1,j)))*inv(w[j])%p
  assert (sum(M[j])+g-cs[j])%p==0;B.append(w)
 d=[(g*c+v-c*c*inv(2))%p for c,v in zip(cs,mulv(M,cs))];nd=mulv(M,d);features=[O,cs,[c*c%p for c in cs],[c**3%p for c in cs],d];u=solve(list(zip(*features)),[-v for v in nd])+[1];assert u==receipt['rho']
 rho=[0]*4
 for j,v in enumerate(u[:4]):
  for k in range(j+1):rho[k]=(rho[k]+(-1)**k*comb(j,k)*v)%p
 h=[p-1,inv(g)];P=[2,(-4*inv(g))%p,inv(g*g)] # h²−2h−1 with h=y/g−1
 z=[integral(mul(mul(rho,P),powp(h,k))) for k in range(3)];assert z==receipt['mom'] and z[0]==0 and z[1];S=z[2]*inv(z[1])%p;assert S==receipt['S']
 nu=[w*inv(40320*g**3)%p for w in B[-1]];assert nu==receipt['nu']
 return M,S
cs=earlyclocks();M,S=measure(cs);lateh=[((1-c)*inv(g)-1)%p for c in cs];ml=[[a*inv(g)%p for a in r] for r in M]
@lru_cache(None)
def las(w):
 if not w:return O
 v=las(w[1:]);return ([a*b%p for a,b in zip(lateh,v)] if w[0]=='H' else mulv(ml,v))
def sc(w):
 q=[1]
 for c in w:
  z=[0]+[a*inv(g)* (1 if c=='H' else inv(i+1)) for i,a in enumerate(q)];q=[(a-b)%p for a,b in zip(z,q+[0])]
 return integral(q)
words=['','H','HH','HN','HHH','NH','NN','HHN','HNH','HNN','NHH','NNH','HHHH','HHHN','HHNH','HNHH','HNNH','HHHHH','NHHH','HHHNH','HHNHH','HNHHH','HHHHHH','HNNHH','HHHNHH','HHNNH','HNHNH','HHHHNH','HNNNH','HHHNNH','HHNHHH','HNHHHH','HHHHHHH','HNNHHH','HHHNHHH']
targs=list(map(sc,words));donors=[a for a in range(p) if (a*a-2*a-1)%p==0];assert len(donors)==2
def block(s,t):
 a,b=donors;h=[0,a,b,s,t];n=[[0]*5 for _ in range(5)];n[1][0]=a;n[2][0]=b
 for j in [3,4]:
  x=h[j];Y=(x*x-2*x-1)*inv(2)%p;Z=x*Y*inv(2)%p;u,v=solve([[a,b],[a*a,b*b]],[Y,Z]);n[j][0:3]=[(x-u-v)%p,u,v]
 @lru_cache(None)
 def fr(w):
  if not w:return O
  y=fr(w[:-1]);return [v*t%p for v,t in zip(y,h)] if w[-1]=='H' else mulv(n,y)
 rows=[]
 for w in words:
  m=[[0]*5 for _ in range(5)]
  for j,op in enumerate(w):
   if op=='N':
    for i,r in enumerate(las(w[j+1:])):
     for k,c in enumerate(fr(w[:j])):m[i][k]+=r*c
  rows.append(fr(w)+las(w)+sum(m,[]))
 z=solve(rows,targs);b0=z[:5];b1=z[5:10];T=z[10:];assert b0[0]==0
 if not all(b1):raise ValueError('unpaid b')
 l=[r[0] for r in n]
 U=[(y-a)*(y-b)*(y-s)*(y-t)%p for y in lateh];m=[c*d%p for c,d in zip(b1,U)]
 if not all(m):raise ValueError('sample pole')
 z0=sum(B*e*e for B,e in zip(b0,l))%p;z1=sum(B*e*e*y for B,e,y in zip(b0,l,h))%p
 for i,y in enumerate(lateh):r=T[5*i]**2*inv(b1[i]);z0+=r;z1+=y*r
 return [4*z0*prod(m)%p,4*z1*prod(m)%p]
xs=[];outputs=[]
for s in range(p):
 t=(S-s)%p;T=s*t%p
 if s in donors or t in donors or s==t or T in xs:continue
 try:d=block(s,t)
 except ValueError:continue
 xs.append(T);outputs.append(d)
 if len(xs)==6:break
assert len(xs)==6
V=[[pow(t,j,p) for j in range(6)] for t in xs];fs=[solve(V,b) for b in zip(*outputs)];assert fs==receipt['F']
a=mul(fs[0],receipt['left']);b=mul(fs[1],receipt['right']);assert [(k+j)%p for k,j in zip(a,b)]==[1]+[0]*9
print('literal paid cut search and full signed five-prefix rank at 97,35; actual cubic boundary pair sum',S)
print('six independent 35-by-35 one-crossing physical block solves at distinct products',xs,'reconstruct both original quintics')
print('two literal nonlinear physical square reads and the complete degree-preserving Bezout identity pass')
