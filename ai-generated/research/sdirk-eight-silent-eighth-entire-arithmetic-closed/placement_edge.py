"""Exact stdlib double-early-Gauss check in Z[v], v^2=2; no CAS or projection replay."""
def add(a,b):return a[0]+b[0],a[1]+b[1]
def mul(a,b):return a[0]*b[0]+2*a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def sg(x,n):return x[0]*n,x[1]*n
def L(a):
 v=(1,0);o=[]
 for c in (1,-20,90,-140,70):o.append(sg(v,c));v=mul(v,a)
 return o[::-1]
def result(a,b):
 A,B=L(a),L(b);O=(0,0)
 rows=[[O]*j+A+[O]*(3-j) for j in range(4)]+[[O]*j+B+[O]*(3-j) for j in range(4)]
 z={0:(1,0)}
 for row in rows:
  r={}
  for mask,f in z.items():
   for j,h in enumerate(row):
    if not(mask&(1<<j)) and h!=O:
     m=mask|(1<<j);r[m]=add(r.get(m,O),sg(mul(f,h),(-1)**((mask>>(j+1)).bit_count())))
  z=r
 return z[255]
for name,B in [('star',(2,-1)),('arithmetic',(3,2))]:
 x,y=result((2,1),B);N=x*x-2*y*y
 assert N
 print(name,'8x8 scaled fourth Legendre resultant x+y*sqrt(2):',x,y,'absolute norm',abs(N))
