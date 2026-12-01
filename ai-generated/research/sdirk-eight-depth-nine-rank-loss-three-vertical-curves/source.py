"""Original symmetric rank cofactors; exact monic divided differences at the three vertical sections."""
from pathlib import Path
import sys
from functools import reduce
from flint import fmpz_mpoly_ctx as ZZ,fmpz_poly as Z
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent/'sdirk-eight-depth-nine-unequal-ratios-finite-diagonals'))
import quartic as q
T=ZZ.get(('g','S','P'));A=ZZ.get(('g','s'))
def prim(x):
 assert not x.is_zero();return x//x.content()
def symmetric(f):
 g,S,P=T.gens();d=f.to_dict();n=max(f.degrees()[1:]);h=[T.constant(2),S]
 for j in range(2,n+1):h.append(S*h[-1]-P*h[-2])
 assert all(d.get((i,k,j),0)==a for(i,j,k),a in d.items())
 ans=sum(a*g**i*P**k*(1 if j==k else h[j-k])for(i,j,k),a in d.items()if j>=k)
 return prim(ans)
def inputs():
 R=ZZ.get(('g','u','v'));g,u,v=R.gens();q0,M=q.m.core(g,u,v);guard=g**4*u**3*(u-1)**2*(u-2)*v**3*(v-1)**2*(v-2)
 def quotient(x,y):
  h,r=divmod(x,y);assert r.is_zero();return h
 co=[quotient(z,guard)for z in q0];o=q.m.o;W=o.integral(o.N(o.N(o.head(g,u),g),g),o.N(o.head(g,v),g))
 z=[quotient(co[0],W),co[1]+co[2],quotient(co[1]-co[2],u-v),co[3],q.original()]
 hs=[symmetric(f)for f in z]
 assert [a.degrees()for a in hs]==[(16,9,9),(24,12,12),(23,11,11),(25,12,12),(16,15,14)]
 return hs
def vertical(c,hs):
 g,S,P=T.gens();G,y=A.gens()
 def base(z):
  return sum(a*G**i*y**j*(c*(y-c))**k for(i,j,k),a in z.to_dict().items())
 one=[base(f)for f in hs[:4]];gcd=reduce(lambda x,y:x.gcd(y),one);gs=[(f,e)for f,e in gcd.factor()[1]if f.degrees()==(3,3)]
 assert len(gs)==1 and gs[0][1]==1;C=gs[0][0];out=[]
 for h,a in zip(hs[:4],one):
  b=T.from_dict({(i,j,0):k for(i,j),k in a.to_dict().items()});z,t=divmod(h-b,P-c*(S-c));assert t.is_zero()and(a%C).is_zero();out.append(z)
 assert [h.degrees()for h in out]==[(16,8,8),(24,11,11),(23,10,10),(25,11,11)]
 return C,out,hs[-1]
def syl(a,b,m,n):
 d,e=a.degree(),b.degree()
 if d<0 or e<0 or(d<m and e<n):return 0
 return int(a.resultant(b))*(int(a[d])**(n-e)if d==m else (-1)**(n*(m-d))*int(b[e])**(m-d))
def interpolate(vals,x0):
 a=Z([]);b=Z([1]);fac=1
 while vals:
  t,r=divmod(vals[0],fac);assert r==0;a+=t*b;vals=[y-x for x,y in zip(vals,vals[1:])];b*=Z([-x0,1]);x0+=1;fac*=max(1,b.degree())
 return a
def inner(f,h):
 def tab(w):
  w0=w.to_dict();dg,ds,dp=w.degrees();return [[Z([w0.get((i,j,k),0)for i in range(dg+1)])for j in range(ds+1)]for k in range(dp+1)]
 x,y=tab(f),tab(h);m=len(x)-1;n=len(y)-1;cg=f.degrees()[0]*n+h.degrees()[0]*m;f0=max(j+k for i,j,k in f.to_dict());h0=max(j+k for i,j,k in h.to_dict());cs=f0*n+h0*m-m*n;x0=-cg//2;y0=-cs//2;rows=[]
 for z in range(x0,x0+cg+1):
  tr=[[[p(z)for p in row]for row in table]for table in (x,y)];aa,bb=[[Z(w)for w in t]for t in tr]
  rows.append(interpolate([syl(Z([a(t)for a in aa]),Z([b(t)for b in bb]),m,n)for t in range(y0,y0+cs+1)],y0))
 tc=[interpolate([r[i]for r in rows],x0)for i in range(cs+1)]
 return prim(A.from_dict({(i,j):k for j,v in enumerate(tc)for i,k in enumerate(v)if k}))
def outer(C,R):
 m=C.degrees()[1];n=R.degrees()[1];cap=m*R.degrees()[0]+n*C.degrees()[0];x0=-cap//2
 def tab(p):
  y=p.to_dict();dg,ds=p.degrees();return [Z([y.get((i,j),0)for i in range(dg+1)])for j in range(ds+1)]
 a,b=tab(C),tab(R);return prim(interpolate([syl(Z([h(x)for h in a]),Z([h(x)for h in b]),m,n)for x in range(x0,x0+cap+1)],x0))
def fi(p,w):
 from flint import fmpz_mod_mpoly_ctx as MC
 U=MC.get(('g','S','P'),p);return U.from_dict({k if len(k)==3 else (*k,0):int(a)%p for k,a in w.to_dict().items()})
