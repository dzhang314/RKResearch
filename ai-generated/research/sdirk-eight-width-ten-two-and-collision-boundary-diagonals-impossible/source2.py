from pathlib import Path
import sys
D2=Path(__file__).resolve().parent;S0=D2.parent/'sdirk-eight-width-ten-zero-one-boundary-diagonals-impossible';sys.path.insert(0,str(S0))
from sections import *
def line(h,ax):
 if ax=='2':return axis(h,2)
 w=defaultdict(int)
 for(i,j,k),x in h.to_dict().items():w[int(i),int(j)+2*int(k)]+=int(x)*2**int(j)
 return ZZ.get(('g','r')).from_dict(dict(w))
def allfields(w,ax):
 f,h=map(lambda a:line(a,ax),w[:2]);ret={};factors=[]
 for z in (f,h):
  content,p=z.factor();assert content!=0;factors.append(p)
 print('two original restricted input factorizations',ax,[[(m.degrees(),v)for m,v in row]for row in factors],flush=True)
 for t,m in factors[0]:
  for r,n in factors[1]:
   if not t.degrees()[1]and not r.degrees()[1]:continue
   ff=uni(t.resultant(r,1));assert not ff.is_zero()
   for q,k in ff.factor()[1]:
    pol=tuple(map(int,canon(q)));ret[pol]=ret.get(pol,0)+int(k*m*n)
 z=Z([1])
 for l,m in ret.items():z*=Z(list(l))**m
 print('full primitive original restricted determinant (degree,origin)',ax,z.degree(),next(i for i,c in enumerate(z)if c),flush=True)
 return fullfactors(z,ax,ret),z
def fullfactors(f,ax,known=None):
 if known is None:piece=[(canon(a),m)for a,m in f.factor()[1]]
 else:piece=[(Z(list(x)),m)for x,m in known.items()]
 # Calls may instead pass a pre-factored original determinant to avoid factoring the product again.
 out={};d0={}
 for a,m in piece:
  if a.degree()<=1:d0[tuple(map(int,a))]=int(m)
  else:out[a.degree()]=(a,m)
 assert d0=={(0,1):276 if ax=='2'else 102,(-1,6):4}
 assert {h:m for h,(q,m)in out.items()}==({75:1,563:1}if ax=='2'else{70:2,180:2,284:1,728:1})
 return {h:q for h,(q,m)in out.items()}
def original2(w,ax):
 if ax=='2':return allfields(w,ax)
 # Factoring the complete 1618-degree product is unnecessary: multiplicativity is an equality
 # of the original polynomial determinants (we do not take gcds of modular fields).
 return allfields(w,ax)
def direct2(ax):
 import literal as l
 U=C.from_dict(l.lf.ld.literal());V=C.from_dict(l.alt.literal())
 def one(f):
  a=defaultdict(int)
  for(i,j,k),c in f.to_dict().items():
   if ax=='2':a[int(i),int(k)]+=int(c)*2**int(j)
   else:a[int(i),int(j)+int(k)]+=int(c)
  M=ZZ.get(('g','r')).from_dict(dict(a));m,n=M.degrees();return [Z([int(a.get((i,k),0))for i in range(m+1)])for k in range(n+1)]
 A,B=[one(z)for z in(U,V)];m,n=len(A)-1,len(B)-1;bound=max(k.degree()for k in A)*n+max(k.degree()for k in B)*m
 def rd(k):
  f,h=Z([a(k)for a in A]),Z([b(k)for b in B]);s,t=f.degree(),h.degree()
  if s<0 or t<0 or(s<m and t<n):return 0
  x=int(f.resultant(h));return x*(int(f.leading_coefficient())**(n-t)if s==m else(-1)**(n*(m-s))*int(h.leading_coefficient())**(m-s))
 ys=[rd(k)for k in range(bound+1)];bb=[]
 for j in range(bound+1):
  x,r=divmod(ys[0],factorial(j));assert not r;bb.append(x);ys=[b-a for a,b in zip(ys,ys[1:])]
 x=Z([0,1]);w=Z([])
 for j,q in reversed(list(enumerate(bb))):w=w*(x-j)+q
 assert w(bound+1)==rd(bound+1);print('literal independent complete ordered determinant',ax,m,n,bound,w.degree(),flush=True);return canon(w)
def control(w,f,ax,row,rev):
 p,k=row['p'],row['g'];assert all(p%i for i in range(2,isqrt(p)+1));h=F(list(map(int,f)),p);assert h.degree()==f.degree()and h.gcd(h.derivative()).is_one()and not h(k)
 w0=[at(v,p,k,rev)for v in w];d,points=support(w0,p,rev);t=F([0,1],p);s,pi=(t+2,2*t)if ax=='2'else(2*t,t*t)
 xx,yy=(pi,s)if rev else(s,pi);ff=[sum((int(z)*xx**int(i)*yy**int(j)for (i,j),z in v.to_dict().items()),F([],p))for v in w0[:2]]
 assert [k.degree()for k in ff]==row['line_degrees']==([18,15]if ax=='2'else[36,29]);a=ff[0].gcd(ff[1]);assert a.degree()==1;t=-int(a[0])*pow(int(a[1]),-1,p)%p;s0,y0=int(s(t)),int(pi(t));assert[s0,y0]==row['pair']
 def df(z):
  q=z.to_dict();co=[y0,s0]if rev else[s0,y0];return [sum(int(k[h])*int(a)*pow(co[h],int(k[h])-1,p)*pow(co[1-h],int(k[1-h]),p)for k,a in q.items()if k[h])%p for h in(0,1)]
 a,b=df(w0[0]);x,y=df(w0[1]);jac=(a*y-x*b)*(-1 if rev else 1)%p;assert jac==row['jac']and(rev or d==row['axis_gcd'])
 if row['status']=='unique':assert jac and points==[(s0,y0)]
 else:assert row['status']=='empty'and not points
 print('complete joint projective fibre',ax,f.degree(),p,k,d,points,jac,flush=True)
