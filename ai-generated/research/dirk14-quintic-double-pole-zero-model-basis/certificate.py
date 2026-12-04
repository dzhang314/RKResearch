from flint import arb as F,arb_poly as P,arb_mat as M,ctx
from functools import lru_cache
from itertools import combinations
from math import prod
ctx.dps=230
Z=F(0);O=F(1);X=P([0,1]);u=(5-F(5).sqrt())/10
nz=lambda t:t if 0 not in t else (_ for _ in ()).throw(ZeroDivisionError(str(t)))
def zero(xs,n='1e-82'):
 for x in xs:assert 0 in x and abs(x)<F(n),x
def hp(c):return prod((X-t for t in c),start=P([1]))
def dot(x,y):return sum((a*b for a,b in zip(x,y)),Z)
def cp(x,k):return [t**k for t in x]
def av(a,v):return [dot(t,v)for t in a]
def fit(x,y):
 p=P([])
 for i,t in enumerate(x):
  h=hp(x[:i]+x[i+1:]);p+=h*(y[i]/nz(h(t)))
 return p
def sole(a,v):return a.solve(M([[t]for t in v])).entries()
def rt(p,a,b):
 a,b=F(a),F(b);sa=p(a)>0;assert(sa and p(b)<0)or(p(a)<0 and p(b)>0)
 for _ in range(665):
  q=((a+b)/2).mid();t=p(q)
  if 0 in t:break
  if (t>0)==sa:a=q
  else:b=q
 return a.union(b)
def wider(rest,choice=7):
 s,m,n=map(F,('.75','.05','.49'));me=[Z,s,m,n,O];MM=hp(me);rough0=[s*(1-u),s*u,s];old=[s**4*k for k in[(1+F(5).sqrt())/1800,(1-F(5).sqrt())/1800,-O/180]];mom=[[((MM*X**(i+j)).integral())(1) for i in range(6)]+[Z]for j in range(4)];mom.extend([cp([x],0)+[x**j for j in range(1,6)]+[a] for a,x in zip(old,rough0)]);r=sole(M(mom),[Z]*4+[t*f for t,f in zip(rough0,old)]);P5=P(r[:6]);tau=r[-1];Q=(X-tau)**2;roots=[rt(P5,l,h)for l,h in[('.15','.18'),('.30','.33'),('.63','.66'),('.84','.88'),('.94','.97')]];nodes=me+roots;W=[]
 for i,t in enumerate(nodes):
  p=hp(nodes[:i]+nodes[i+1:]);W.append(p.integral()(1)/nz(p(t)))
 for w in W:nz(w)
 B10=rough0+list(map(F,rest));B=hp(B10);CQ=fit(roots,[-Q(t)**2/nz(om*P5.derivative()(t)*B(t))for t,om in zip(roots,W[5:])]);kap=1/nz(CQ[4]);fresh=[rt(CQ,roots[i],roots[i+1])for i in range(4)];rr=B10+fresh;G=hp(rr)
 for i,t in enumerate(rr):
  for z in rr[:i]:nz(z-t)
 weights=[kap*Q(t)**2/nz(P5(t)*G.derivative()(t))for t in rr];fv=[P5(t)/nz(t-tau)for t in rr];gv=[P5(t)/nz(Q(t))for t in rr];nz(P5(tau));zbi=sum((B*g*g*f for B,g,f in zip(weights,gv,fv)),Z);zero([zbi+kap*P5(tau)**2/G(tau)]);nz(zbi)
 for j in range(14):zero([dot(weights,cp(rr,j))+dot(W[:5],cp(me,j))-O/(j+1)])
 for j in range(2):zero([sum((b*g**3*(c-tau)**3*c**j for b,g,c in zip(weights,gv,rr)),Z)])
 for j in range(11):zero([sum((b*g*c**j for b,g,c in zip(weights,gv,rr)),Z)])
 for j in range(8):zero([sum((b*g*g*c**j for b,g,c in zip(weights,gv,rr)),Z)])
 rg=lambda i:(rr[i],weights[i],fv[i],gv[i]);clean=lambda j:(me[j],W[j],Z,Z)
 ref=[[Z],[u/2,u/2],[u/6,(5-7*u)/6,O/6],[(5*u-5)/(-30),(-15*u+10)/(-30),-5*(7*u-2)/(-30),-(u-1)/2],[O/6,-(-20*u+15)/6,-5*(u-1)/6,-5*(u-1)/2,Z],[O/12,Z,5*O/12,5*O/12,O/12,Z]];a=[[s*k for k in row]+[Z]*(20-len(row))for row in ref];c0=[Z,s*u,*rough0,s];hh=[v-c**3/3 for v,c in zip(av(a,cp(c0,2)),c0)];ff=av(a,hh);zero([ff[i]-old[j] for j,i in enumerate([2,3,4])]);zero([hh[i]for i in [0,2,3,4,5]])
 rows=[clean(0),(c0[1],Z,ff[1],ff[1]/nz(c0[1]-tau)),*[rg(i)for i in range(3)],clean(1),*[rg(i)for i in range(3,6)],clean(2),clean(3),*[rg(i)for i in range(6,14)],clean(4)];c,b,f,g=map(list,zip(*rows));h=[Z,hh[1]]+[Z]*18
 cc=[cp(c,j)for j in range(7)];inputs=cc[:5]+[h,f];targets=[c,[t*t/2 for t in c],[t**3/3+v for t,v in zip(c,h)]]
 def target(k,v,scl):
  res=[q-scl[i]for i,q in enumerate(av(a,v))];pol=fit([c[2],c[4]],[res[i]/nz(f[i])for i in [2,4]]);hh1=(res[1]-pol(c[1])*f[1])/nz(h[1]);return [v+pol(t)*ff+hh1*hv for t,ff,hv,v in zip(c,f,h,scl)]
 for k in [3,4]:targets.append(target(k,cc[k],[t**(k+1)/(k+1)for t in c]))
 targets.extend([f,target(0,f,[Z]*20)]);S=M([t[:7]for t in inputs]);nz(S.det())
 for i in range(6):zero([dot(a[i],v)-t[i]for v,t in zip(inputs,targets)])
 a.append(sole(S,[v[6]for v in targets])+[Z]*13)
 for j,en in enumerate([cc[5],[c0*f0 for c0,f0 in zip(c,f)]]):
  ix=[2,3,4,6]+([7]if j else[]);bs=([t**6/6 for t in c]if j==0 else[Z]*20);vv=av(a,en);U=fit([c[i]for i in ix],[(vv[i]-bs[i])/nz(g[i])for i in ix]);ha=(vv[1]-bs[1]-g[1]*U(c[1]))/nz(h[1]);tgt=[q+z*U(t)+v*ha for q,z,t,v in zip(bs,g,c,h)];zero([p-q for p,q in zip(vv,tgt)]);inputs.append(en);targets.append(tgt);size=8+j;S=M([t[:size]for t in inputs]);nz(S.det());a.append(sole(S,[z[size-1]for z in targets])+[Z]*(20-size))
 for i in range(9,20):a.append(sole(S,[v[i]for v in targets])+[Z]*11)
 L,T=adj(c,b,g,choice);nj=20-choice
 def lA(l,a):return [sum((l[i]*a[i][j]for i in range(20)),Z)for j in range(20)]
 dif=[[v-z for v,z in zip(t,lA(l,a))]for l,t in zip(L,T)];V=M([r[nj:]for r in L]);corr=V.solve(M(dif)).tolist();zero([z for i,row in enumerate(corr,nj)for j,z in enumerate(row)if j>i]);zero([dot(d,v)for d in dif for v in inputs])
 for i,row in enumerate(corr,nj):
  for j,z in enumerate(row):
   if j<=i:a[i][j]+=z
 for v,t in zip(inputs,targets):zero([x-y for x,y in zip(av(a,v),t)])
 for l,t in zip(L,T):zero([x-y for x,y in zip(lA(l,a),t)])
 return locals()
def adj(c,b,g,LN,yy0=None):
 y=[O-z for z in c];p0=lambda t:Z
 # First entry is the measured terminal origin in reverse coordinates, followed by genuine roughs.
 rev=list(range(len(c)-2,len(c)-LN-1,-1));ys=[y[i]for i in rev];gs=[g[i]for i in rev];assert all(0 not in t for t in gs)
 seq=[(1,0),(2,0),(3,0),(0,1),(4,0),(1,1),(5,0),(2,1)][:LN-1];cols=[[z**m*mark**k for z,mark in zip(ys,gs)]for m,k in seq];pol=[P([])];rs=[]
 def base(k,x):m,gg=seq[k];return Z if gg else x**(m+1)/(m+1)
 def zt(k,i):return base(k,ys[i])+gs[i]*pol[k](ys[i])
 for i in range(1,LN):
  if i>1:
   k=i-1;v=fit(ys[:k],[(dot(cols[k],rr)-base(k,ys[j]))/nz(gs[j])for j,rr in enumerate(rs)]);pol.append(v)
  rr=sole(M([row[:i]for row in cols[:i]]),[zt(k,i-1)for k in range(i)]);rs.append(rr)
 for j,rr in enumerate(rs):zero([dot(rr,column)-zt(k,j)for k,column in enumerate(cols)])
 L=[b]+[[B*z**m*gg**k for B,z,gg in zip(b,y,g)]for m,k in seq];T=[[B*t for B,t in zip(b,y)]]+[[B*(base(k,z)+gg*pol[k](z))for B,z,gg in zip(b,y,g)]for k in range(LN-1)]
 return L,T
@lru_cache(None)
def tr(n):
 if n==1:return((),)
 small=[(j,t)for j in range(1,n)for t in tr(j)]
 def it(k,i):
  if not k:yield ();return
  for j in range(i,len(small)):
   h,t=small[j]
   if h>k:break
   for p in it(k-h,j):yield(t,)+p
 return tuple(it(n-1,0))
@lru_cache(None)
def sz(t):return 1+sum(sz(v)for v in t)
@lru_cache(None)
def fact(t):return sz(t)*prod(fact(v)for v in t)
def verify():
 H=wider('.26 .4 .82 -.3 -.15 .02 .10'.split(),7);c,b,f,g,A=[H[k]for k in('c','b','f','g','a')]
 P5,tau,zv,wt,me,W,G,kap=[H[k]for k in('P5','tau','roots','W','me','W','G','kap')];D=hp(me[1:]+zv);ll=fit(zv,[(z-tau)/nz(w*D.derivative()(z))for z,w in zip(zv,W[5:])]);hh=[]
 for t,bb,gg in zip(c,b,g):
  if bb.is_zero()or t.is_zero():hh.append(Z)
  elif gg.is_zero():hh.append(1/nz(bb*D.derivative()(t)))
  else:hh.append(ll(t)/nz(t-tau))
 cols=[[vv*t**j for vv,t in zip(f,c)]for j in range(3)]+[hh];rows=[[bb*t**j for bb,t in zip(b,c)]for j in range(8)]+[[bb*gg*t**j for bb,gg,t in zip(b,g,c)]for j in range(5)]+[[bb*gg*ff for bb,gg,ff in zip(b,g,f)]]
 zero([dot(q,v)for q in rows for v in cols]);ids=list(range(6,20));minor=nz(M([[q[i]for i in ids]for q in rows]).det());cminor=nz(M([[v[i]for v in cols]for i in(2,3,4,5)]).det());actual=nz(hh[5]);nz(P5(tau))
 print('quintic scalar pole',tau.str(14),'five virtual roots',*[z.str(10)for z in zv]);print('four compensators',*[z.str(12)for z in H['fresh']]);print('physical mixed moment',H['zbi'].str(12),'full determinant',minor.str(9),'four basis vectors determinant',cminor.str(9),'new line at the early measured site',actual.str(12))
 @lru_cache(None)
 def vec(t):
  vv=[O]*20
  for ch in t:vv=[z*y for z,y in zip(vv,child(ch))]
  return vv
 @lru_cache(None)
 def child(t):return av(A,vec(t))
 cnt=0;worst=Z
 for j in range(1,12):
  rr=[dot(b,vec(t))-O/fact(t)for t in tr(j)];zero(rr);cnt+=len(rr);worst=max(worst,max(abs(z).upper()for z in rr))
 assert cnt==3047;gt=tr(12);bad=[(i,z)for i,t in enumerate(gt)if 0 not in(z:=dot(b,vec(t))-O/fact(t))];assert len(bad)==461
 print('complete forward / adjoint identities',len(H['inputs']),len(H['L']),'all original trees through eleven',cnt,'largest outward error',worst.str(9));print('separated size-twelve residuals',len(bad),'first tree',gt[bad[0][0]],'first residual',bad[0][1].str(13))
 return c,b,A
if __name__=='__main__':verify()
