"""Compact reduced G12 terminal determinant and certified fine dyadic inputs. Pass --vectors for the finite Lean vector too."""
from real import *
from math import lcm
G,sg=rankzero()[0];gf=lft(G);rg=lft(sg);M=cal()[0];rdk=lambda v:red(v%gf)
def rf(f):
 v=zero
 for j in reversed(range(f.degrees()[4]+1)):
  v=rdk(v*rg+coeff(f,4,j))
 return v
D=[]
for ids in ((0,1,2),(0,1,3)):
 a,b,c=[list(map(rf,M[i])) for i in ids]
 f=zero
 for i in range(3):f+=rdk(a[i]*rdk(b[(i+1)%3]*c[(i+2)%3]-b[(i+2)%3]*c[(i+1)%3]))
 D.append(rdk(f))
f,h=D
n,m=f.degrees()[3],h.degrees()[3];assert (n,m)==(3,4)
a=[coeff(f,3,j) for j in reversed(range(n+1))];b=[coeff(h,3,j) for j in reversed(range(m+1))]
mat=[[None]*j+a+[None]*(m-1-j) for j in range(m)]+[[None]*j+b+[None]*(n-1-j) for j in range(n)]
S={0:one}
for row in mat:
 nx={}
 for mask,w in S.items():
  for j,r in enumerate(row):
   if r is None or mask&1<<j:continue
   mm=mask|1<<j;nx[mm]=nx.get(mm,zero)+(-1)**(mask>>(j+1)).bit_count()*rdk(w*r)
 S=nx
W=rdk(S[(1<<(m+n))-1]);den=lcm(*(int(x.q) for x in W.to_dict().values()));W=rdk(den*W)
print('Exact positive-scale terminal determinant coordinates',len(W),'maxbits',max(int(c).bit_length() for c in W.to_dict().values()), 'denbits',den.bit_length())
vv=[[[int(W.to_dict().get((t,u,i,0,0),0)) for i in range(12)] for u in range(3)] for t in range(2)]
import real as rr
rr.bits=1536; rr.N=1<<1536
ts=br(fmpq_poly([-1,0,2]),[-708,707]);us=br(fmpq_poly([2,-1,-4,1]),[-762,636,4124])
gl=br(G, se[0]);
if args.vectors:print('TABLE',vv)
def feval(co,x):
 a=BI(0)
 for c in co[::-1]:a=a*x+c
 return a
for vi,gr in enumerate(gl):
 vals=[]
 for tr in ts:
  for ur in us:
   x=feval([feval([feval(cc,gr) for cc in cx],ur) for cx in vv],tr).sign()
   vals.append(x)
 print(vi,vals)

if args.vectors:print('BOXES', [[(x.l,x.h) for x in v] for v in (gl,ts,us)])
