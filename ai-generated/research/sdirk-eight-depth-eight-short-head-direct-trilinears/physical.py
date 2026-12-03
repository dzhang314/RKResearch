"""Exercise the actual oriented five-slot cut and independent three-slot centering equations."""
from random import Random
r=Random(50213)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def read(n,c,w,f,o):
 for op in o:
  if op is None:f=[dot(row,f)for row in n]
  else:a,d=op;f=[(d*x-a)*v for x,v in zip(c,f)]
 return dot(w,f)
nD=same=silent=0;total=0
for level in (3,5):
 h=[j for j in range(9) for _ in range(1+(j==level))]
 for k in range(180):
  g=r.choice([-2,-1,1,2]);s=(1,2)[k%2];t=r.choice([-3,-1,1,2,3])
  if level==5:s,t=t,s
  c=[r.randrange(-5,6)for j in h]
  for i,j in enumerate(h):
   if j<=2:c[i]=g*(1+j*s)
   if j>=6:c[i]=1-g*(1+(8-j)*t)
  n=[[r.randrange(-2,3)if h[a]>h[b]else 0 for b in range(10)]for a in range(10)]
  z=[r.randrange(-2,3)for _ in h]
  u=[r.randrange(-2,3)if j>=3 else 0 for j in h];v=[r.randrange(-2,3)if j<=5 else 0 for j in h]
  if k%11==0:v=[0 if j==5 else e for e,j in zip(v,h)]
  if k%8==0:
   i=h.index(level);c[i+1]=c[i]
  def pair(N,C,levels,v0,u0,w,short):
   m=3 if short else 5;L=[j for j in (3,4,5)if j!=m];a,b=L
   W=lambda ops:read(N,C,v0,u0,ops);D=W([None,None]);A,B=[W([(0,1)if k==i else None for k in (3,4,5)])for i in L]
   # This is the cone support of the full coordinate, not a recovered quotient.
   assert W([None]*3)==0 and A==D*C[levels.index(a)] and B==D*C[levels.index(b)]
   def flag(E,T,direct):
    ops=[None]*5
    if E:ops[a-3]=(C[levels.index(a)],1) if direct else (A,D)
    if T:
     for j in (6,7):ops[j-4]=(C[levels.index(j)],1)
    return read(N,C,w,u0,ops)
   q=[]
   for direct in (True,False):
    q.append([flag(0,0,direct),flag(1,0,direct),flag(0,1,direct),flag(1,1,direct)])
    j,l,m,n=q[-1];assert j*n-l*m==0
   assert q[1]==[q[0][0],D*q[0][1],q[0][2],D*q[0][3]]
   return D,A,B
  sh=level==3;D,A,B=pair(n,c,h,v,u,z,sh)
  dt,at,bt=pair(list(zip(*n)),[1-x for x in c],[8-x for x in h],u,v,[1]*10,not sh)
  assert (dt,at,bt)==(D,D-B,D-A)
  total+=1;nD+=int(not D);same+=int(c[h.index(level)]==c[h.index(level)+1]);silent+=int(0 in z)
assert nD>0 and same>0 and silent>0
print(total,'two-orientation physical cut fixtures;',nD,'vanishing common slopes,',same,'equal doubled clocks,',silent,'with a silent output.')
print('Singleton homogeneous pair (A,D)=D times (clock,1), all four a|cd entries, and reflected original clock complement verified without division.')
