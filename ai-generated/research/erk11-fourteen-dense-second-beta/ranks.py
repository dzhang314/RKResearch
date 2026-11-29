from construct import *
import nf,json
def load(fn):
 z=json.load(open(fn));p=z['theta_minpoly_ascending'];init(p);th=make([0,1]+[0]*7,p[-1])
 dec=lambda r: inter(th,[Q(x)for x in r])
 A=[[dec(v)for v in row]for row in z['A']];b=[dec(v)for v in z['b']]
 return A,b
def pivots(rows):
 base={};idx={}
 for k,row in enumerate(rows):
  r=row[:]
  for j in range(len(r)):
   v=r[j]
   if not v:continue
   if j not in base:base[j]=[u*v.inv()for u in r];idx[j]=k;break
   r=[a-v*b for a,b in zip(r,base[j])]
 return base,idx
if __name__=='__main__':
 A,b=load(Path(__file__).with_name('literal.json'));T,S,R=profiles(A,9)
 for m,n in [(11,6),(11,7),(13,8),(14,7),(14,8),(14,9)]:
  re=[r[:m] for r,s in zip(R,S)if s<=n];sz=[s for s in S if s<=n];p,h=pivots(re);P,j=pivots([r+[N(Q(factorial(s-1),factorial(s+k))) for k in [0,1,2,3,4]]for r,s in zip(re,sz)]);print(m,n,'rank',len(h),'joint',len(j),'time/vectors',list(h.values()),flush=True)
  if (m,n)==(14,8):
   for k in (0,1,2,3):
    rk=len(pivots([r+[N(Q(factorial(s-1),factorial(s+k)))]for r,s in zip(re,sz)])[0]);assert rk==[15,15,14,14][k];print(k,'single',rk,flush=True)
 print('endpt q2 value',b[-1].serialize(),flush=True)
