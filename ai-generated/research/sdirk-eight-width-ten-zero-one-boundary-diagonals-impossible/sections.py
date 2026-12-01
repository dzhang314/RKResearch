from fields import *
from flint import nmod_mpoly_ctx as NM
def at(x,p,k,rev=False):
 R=NM.get(('s','y'),p);q=defaultdict(int);pw=[pow(k,i,p)for i in range(x.degrees()[0]+1)]
 for(i,a,b),w in x.to_dict().items():ind=(int(b),int(a))if rev else(int(a),int(b));q[ind]=(q[ind]+int(w)*pw[int(i)])%p
 return R.from_dict(dict(q))
def det1(a,b,p):
 d=a.resultant(b,1).to_dict();assert all(not j for i,j in d);return F([int(d.get((i,0),0))for i in range(max([int(i)for i,j in d]+[-1])+1)],p)
def support(w,p,rev=False):
 n=[18,15,43,44];ds=[z.to_dict()for z in w];T=[F([int(d.get((i,k-i),0))for i in range(k+1)],p)for k,d in zip(n,ds)]
 assert any(z.degree()==m for z,m in zip(T,n))and reduce(lambda a,b:a.gcd(b),T).is_one()
 A,B,C,H=w
 x=det1(A,B,p)
 for a,b in ((B,C),(A,H),(B,H),(A,C))if not rev else((A,C+H),(B,C-H),(A,H),(B,C)):
  if x.is_one():break
  x=x.gcd(det1(a,b,p))
 assert not x.is_zero();ans=[]
 for y,m in x.factor()[1]:
  assert y.degree()==1;v=-int(y[0])*pow(int(y[1]),-1,p)%p;pols=[]
  for d in ds:
   cf=[0]*(1+max(j for i,j in d))
   for(i,j),t in d.items():cf[int(j)]=(cf[int(j)]+int(t)*pow(v,int(i),p))%p
   pols.append(F(cf,p))
  rr=reduce(lambda a,b:a.gcd(b),pols);assert not rr.is_zero()
  for t,e in rr.factor()[1]:
   assert t.degree()==1;z=-int(t[0])*pow(int(t[1]),-1,p)%p;ans.append((z,v)if rev else(v,z))
 return x.degree(),sorted(set(ans))
def verify(w,f,row,ax,rev):
 p,k=row['p'],row['g'];assert all(p%z for z in range(2,isqrt(p)+1));z=F(list(map(int,f)),p);assert z.degree()==f.degree()and not z(k)and z.gcd(z.derivative()).is_one()
 W=[at(t,p,k,rev)for t in w];d,pt=support(W,p,rev);tt=F([0,1],p)
 p1,p2=tt+ax,ax*tt
 if rev:p1,p2=p2,p1
 def rr(w):
  d=w.to_dict();return sum((int(x)*p1**int(i)*p2**int(j)for(i,j),x in d.items()),F([],p))
 r,q=map(rr,W[:2]);root=r.gcd(q);assert(r.degree(),q.degree(),root.degree())==(18,15,1);t=-int(root[0])*pow(int(root[1]),-1,p)%p;s,y=(t+ax)%p,ax*t%p
 def pp(w):
  d=w.to_dict();coords=(y,s)if rev else(s,y)
  return [sum(int(v)*int(k[h])*pow(coords[h],int(k[h])-1,p)*pow(coords[1-h],int(k[1-h]),p)for k,v in d.items()if k[h])%p for h in (0,1)]
 a,b=pp(W[0]);c,e=pp(W[1]);jac=(a*e-b*c)*(-1 if rev else 1)%p;assert [s,y]==row['pair']and jac==row['jac'] and (rev or d==row['axis_gcd'])
 if row['status']=='unique':assert pt==[(s,y)]and jac
 else:assert row['status']=='empty'and not pt
 return (p,k,d,pt,jac)
