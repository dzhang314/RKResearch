import sys
from pathlib import Path
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'sdirk-eight-silent-eighth-arithmetic-genuine-terminal-curve'))
from genuine import *
from fifth_graph import yy,gg,rr,ss,Y,tt,uu,cz,zY,iY
from time import monotonic
def div6(f,w):
 if w.degrees()[1]>0:
  mat=[[cz(rd(w*uu**j),1,i) for j in range(3)] for i in (1,2)];b,c=mat
  co=rd(sum((uu**j*rd(b[(j+1)%3]*c[(j+2)%3]-b[(j+2)%3]*c[(j+1)%3]) for j in range(3)),zY));n=rd(w*co);assert n.degrees()[1]==0
 else:co=iY;n=w
 if n.degrees()[0]>0:
  v=cz(n,0,0)-tt*cz(n,0,1);co=rd(co*v);n=rd(n*v)
 assert all(not(e[0] or e[1]) for e in n.to_dict())
 q,r=divmod(rd(f*co),n);assert not r and rd(q*w)==f;return q
def sy6(f,h):
 n,m=f.degrees()[3],h.degrees()[3];a=[cz(f,3,j) for j in range(n,-1,-1)];b=[cz(h,3,j) for j in range(m,-1,-1)]
 rows=[[zY]*i+a+[zY]*(m-i-1) for i in range(m)]+[[zY]*i+b+[zY]*(n-i-1) for i in range(n)]
 z={0:iY}
 for row in rows:
  y={}
  for mask,f in z.items():
   for i,h in enumerate(row):
    if h and not mask&(1<<i):
     k=mask|1<<i;y[k]=y.get(k,zY)+(-1)**((mask>>(i+1)).bit_count())*rd(f*h)
  z=y
 return z[(1<<(n+m))-1]
def qres(f,h):
 a,b,c=[shrink(cz(f,5,i)) for i in (2,1,0)];m=h.degrees()[5];co=[shrink(cz(h,5,i)) for i in range(m,-1,-1)]
 r,s=co[:2];pw=one
 for v in co[2:]:
  pw=red(pw*a);r,s=red(a*s-b*r),red(pw*v-c*r)
 z=red(c*r*r-b*r*s+a*s*s)
 return divK(z,pw)
def hung(a,b,i=4):
 ax=2 if i==4 else 4;n,m=a.degrees()[i],b.degrees()[i]
 big=100000
 def deg(v,j):
  vv=coeff(v,i,j);return -vv.degrees()[ax] if vv else big
 ac=[deg(a,j) for j in range(n,-1,-1)];bc=[deg(b,j) for j in range(m,-1,-1)]
 mm=[[big]*j+ac+[big]*(m-j-1) for j in range(m)]+[[big]*j+bc+[big]*(n-j-1) for j in range(n)]
 N=n+m;u=[0]*(N+1);v=[0]*(N+1);p=[0]*(N+1);way=[0]*(N+1)
 for i in range(1,N+1):
  p[0]=i;j0=0;mins=[10*big]*(N+1);used=[False]*(N+1)
  while True:
   used[j0]=True;i0=p[j0];delta=10*big;j1=0
   for j in range(1,N+1):
    if not used[j]:
     cur=mm[i0-1][j-1]-u[i0]-v[j]
     if cur<mins[j]:mins[j]=cur;way[j]=j0
     if mins[j]<delta:delta=mins[j];j1=j
   for j in range(N+1):
    if used[j]:u[p[j]]+=delta;v[j]-=delta
    else:mins[j]-=delta
   j0=j1
   if not p[j0]:break
  while j0:jj=way[j0];p[j0]=p[jj];j0=jj
 cost=sum(mm[p[j]-1][j-1] for j in range(1,N+1))
 assert cost==sum(u[1:])+sum(v[1:]) and all(u[i+1]+v[j+1]<=mm[i][j] for i in range(N) for j in range(N));return -cost

@lru_cache(None)
def primary():
 ps,E,T,h,j,M=build();W4,Q5=fifth();t0=monotonic()
 _,(A,B,_,_,_,H,D,*_)=geometry('arithmetic');x=1-gg;c=x-gg*uu
 gu=[gg,ss-A,ss-B,x-gg*A,x-gg*B,c-gg*A,c-gg*B,x-gg*ss,c-gg*ss,H,D,yy-A,yy-B,yy-ss,x-gg*yy,c-gg*yy,rr]
 def st(f,ns):
  for v,n in zip(gu,ns):
   if n:f=div6(f,rd(v**n))
  return f
 ms=[[lift(w) for w in row] for row in M]+[W4]
 def detz(a,b,c):return rd(sum((rd(a[i]*b[(i+1)%3]-a[(i+1)%3]*b[i])*c[(i+2)%3] for i in range(3)),zY))
 f=st(detz(ms[0],ms[1],ms[4]),(3,1,1,0,0,0,0,0,0,0,0,1,1,1));print('F true',f.degrees()[2:],flush=True)
 b=sy6(lift(h),f);print('Braw',b.degrees()[2:],flush=True)
 b=st(b,(7,6,6,1,1,1,1,1,1,4));print('Btrue',b.degrees()[2:],flush=True)
 k=qres(Q5,b);print('Craw',k.degrees()[2:],flush=True)
 k=divK(k,red(shrink(D)**4));print('C actual',k.degrees()[2:],'terms',len(k),'T degree bound',hung(T,k),flush=True)
 assert (f.degrees()[2:],b.degrees()[2:],k.degrees()[2:])==((15,2,15,3),(60,0,23,9),(140,0,50))
 return T,k

def run():
 T,k=primary()
 def section(f,p,i):
  return nmod_poly([int(f.subs({0:i}).to_dict().get((0,j),0)) for j in range(f.degrees()[1]+1)],p)
 for p,t0,u0 in ((1129,203,238),(1783,79,191),(65521,181,34073)):
  a,b=[specgs(v,p,t0,u0) for v in (T,k)]
  assert a.degrees()==(45,11) and b.degrees()==(140,50)
  for n in (2,3,4,5):
   aa,bb=section(a,p,n),section(b,p,n)
   if (aa.degree(),bb.degree())==(11,50) and aa.gcd(bb)==1:break
  else:raise AssertionError('missing physical-coordinate source witness')
  seq,dig=cert(aa,bb,p)
  print('fixed gamma',n,'split place',p,t0,u0,'s-degrees and LCs',aa.degree(),aa.leading_coefficient(),bb.degree(),bb.leading_coefficient(),'Bezout',dig,flush=True)
  if args.vectors and p==1129:emit(seq)
  v=un(a.resultant(b,1),p)
  assert v.degree()==3774 and v.leading_coefficient()=={1129:568,1783:17,65521:47071}[p]
  print('univariate gamma residue (not a source degree assertion):',p, v.degree(),v.leading_coefficient(),flush=True)
if __name__=='__main__':run()
