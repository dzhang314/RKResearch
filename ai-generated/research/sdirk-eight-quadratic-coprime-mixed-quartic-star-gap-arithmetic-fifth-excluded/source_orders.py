"""Genuine source-local rank valuations. Use the (n(s),B(s)t-A(s)) regular local system."""
from reduced_centers import *
from finite_blowups import qrep
from collections import defaultdict
def rows_y(q):
 vv=defaultdict(dict)
 for (i,j,k,l,m),a in q.to_dict().items():
  assert not m
  vv[i,l].setdefault(k,{})[j]=a
 out={}
 for ij,rr in vv.items():
  rows=[U([rr.get(k,{}).get(j,0) for j in range(1+max(rr.get(k,{}),default=-1))]) for k in range(1+max(rr))]
  den=lcm(*(int(z.denom()) for z in rows));out[ij]=[(z*den).numer() for z in rows]
 return out
class Local:
 def __init__(self,n,tau):
  self.n=n
  a,b=qrep(tau,n) if tau else (U([]),U([1]));assert int(a.denom())==int(b.denom())==1
  self.a=a.numer();self.b=b.numer();self.memo={}
 def pow(self,x,y):
  if (x,y) not in self.memo:self.memo[x,y]=self.a**x*self.b**y
  return self.memo[x,y]
 def taylor(self,r,j):
  d=len(r)-1
  return sum((comb(k,j)*z*self.pow(k-j,d-k) for k,z in enumerate(r) if z and k>=j),Z([]))
 def valuation(self,q,cap):
  if not q:return cap+1
  ans=cap+1
  for r in rows_y(q).values():
   for j in range(min(ans-1,len(r)-1,cap)+1):
    t=self.taylor(r,j);v=j
    while v<ans and v<=cap:
     if not t:v=cap+1;break
     quo,rem=divmod(t,self.n)
     if rem:break
     t=quo;v+=1
    ans=min(ans,v)
    if not ans:return ans
  return ans
@lru_cache(None)
def srcfacts(i):
 A,B,H,C,L,Y,E,D,e,z,TC,TL,FC,FL,S,T,bs=head();Ws=early(i)[1];p=sixth();rr=rv(Ws.resultant(p,0));u=rr.gcd(op(T,0,2));v=div(rr,u).gcd(S.resultant(T,0));f,R,_,_=early_arith()
 return (Ws,p,u,v,f,R,ev(T,0,g),op(T,0,2))
def go(i,ids):
 nlist=sectors('fourth');gs=source_guards();qs=srcfacts(i)
 for k in ids:
  n=nlist[k][0];q=getcenter(k,n,gs);assert len(q)==2;lc=Local(n,-q[0]);now=time.monotonic()
  vv=[lc.valuation(z,8) for z in qs]
  assert max(vv)<9
  a,b,u,v,f,rr,t,h=vv;K=2*a+4*b-u-v;G=5*f+3*rr-2*t-h
  print('original coefficientwise orders Wz,F6,paid6a,paid6b,f,R,Tt,lcT',i,k,n.degree(),vv,'plane lower orders',K,G,'product',K*G,'seconds',round(time.monotonic()-now,2),flush=True)
if __name__=='__main__':go(int(os.environ.get('RK8_SITE','5')),list(map(int,os.environ.get('RK8_IDS','25,27,24,13,14,15,17,1,18').split(','))))
