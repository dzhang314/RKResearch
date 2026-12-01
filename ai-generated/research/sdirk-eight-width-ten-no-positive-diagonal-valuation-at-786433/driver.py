"""Complete positive-diagonal valuation special fibre, including singular finite ratios and ratio infinity."""
from cones import *
def axes(ds):
 B=ZZ.get(('s','p'));s,y=B.gens();w=[B.from_dict({(j,k):a for(i,j,k),a in d.items()if i==0})for n,d in ds]
 L=s-y-1;M=2*s-y-4;C=6*s*s-12*s*y-18*s+4*y*y+24*y+9
 q,r=divmod(w[0],L**6*M**6*C**3);assert r.is_zero()and q.is_constant()and int(q.to_dict()[0,0])%p
 q,r=divmod(w[1],M*M);assert r.is_zero()and not divmod(q,M)[1].is_zero()and q.total_degree()==11
 return w,q,L,M,C
def getu(a):
 q=Z([int(x)for x in a]);return F(list(map(int,q)),p)
def polys(f):
 w=getu(f);assert w.degree()==f.degree()
 out=f.factor()[1];z=F([1],p)
 for a,m in out:
  q=getu(a);assert q.degree()==a.degree()and q.gcd(q.derivative()).is_one()and z.gcd(q).is_one();z*=q
 return out
def l1(ds):
 w,q,L,M,C=axes(ds);b=ZZ.get(('s','p'));s,y=b.gens();P=w[1].compose(1+s,s);raw=univ(P);assert raw.degree()==13
 fs=polys(raw);assert sorted((k.degree(),m)for k,m in fs)==[(1,1),(1,2),(2,1),(2,1),(3,1),(3,1)]
 x=Z([0,1]);assert any(f.degree()==1 and f(2)==0 and m==2 for f,m in fs)
 for f,m in fs:
  if f.degree()==1 and f(2)==0:continue
  K=NF(f);R=Q([0,1])%K.f;B=35;dt={}
  for n,d in ds:
   if n not in ('S','G','extra010','extra011','extra020','extra021','qrank010','qrank011'):continue
   if LITERAL:
    # First form sigma=1+pi+epsilon over Z, then Taylor the residual pi; independently opposite summation order from jetA.
    A=ZZ.get(('t','z','y'));t,z,y=A.gens();w=A.from_dict(d).compose(t,1+z+y,z).to_dict();dt[n]=B,ta(w,R,z0,K,B)
   else:
    mx=max(i for i,j,k in d);dt[n]=B,jetA({(int(mx-i),int(j),int(k)):a for(i,j,k),a in d.items()},f,B)
  assert solve(K,dt,'finite L1 '+str(f),maxlevel=5)
 print('finite nonshared L1: five complete root fields; r=2 belongs to the shared L2 case',flush=True)
def weight(ds):
 A=ZZ.get(('g','s','y'));t,s,y=A.gens();P=ZZ.get(('a','b'));out=[];leads=[]
 for nn,d in ds:
  v=A.from_dict(d).compose(t,s,2*s-4+y).to_dict();m=min(i+2*k for i,j,k in v)
  if nn in('S','G'):
   assert m==(12 if nn=='S'else 4)
   al=Z([int(v.get((0,j,m//2),0))for j in range(1+max(j for i,j,k in v))]);leads.append(al)
  out.append((nn,{(int(i+2*k-m),int(j),int(k)):a for(i,j,k),a in v.items()}))
 x=Z([0,1]);A=(x-3)**6*(2*x*x-14*x+23)**3;D=(3*x-8)**2*(x**3-9*x*x+24*x-19)**2*(x-4)**3
 for v,f in zip(leads,(A,D)):
  q,r=divmod(v,f);assert r.is_zero() and q.degree()==0 and int(q[0])%p
 a=(x-3)*(2*x*x-14*x+23);b=(3*x-8)*(x**3-9*x*x+24*x-19)*(x-4)
 assert a*Z([-27501,41475,-21554,4654,-357])+b*Z([3121,-1754,238])==1
 assert leads[0].gcd(leads[1]).degree()==0 and getu(leads[0]).gcd(getu(leads[1])).is_one()
 return out
def refs(cuts):
 h=univ(cuts[0].resultant(cuts[1],1));out=[]
 for f,m in polys(h):
  K=NF(f);r=Q([0,1])%K.f;g=[]
  for u in cuts:g=K.gcd(g,coeffs(u,K,r))
  assert len(g)>=2
  for J,v,y in rootsK(K,g):out.append((J,v,y))
 return out,h
def evalat(f,K,s,y):
 m,n=f.degrees();a,b=K.mon(s,0,m),K.mon(y,0,n);return sum((int(c)*K.m(a[i],b[j])for(i,j),c in f.to_dict().items()),z0)
def centres(geo,ds):
 B=ZZ.get(('s','p'))
 if geo=='shared':
  cuts=[B.from_dict({(j,k):a for(i,j,k),a in d.items()if i==0})for n,d in ds]
 else:
  w,q,L,M,C=axes(ds);cuts=[C,q,*w[2:]]
 rs,h=refs(cuts)
 assert h.degree()==(102 if geo=='shared'else 22)
 # Enumerate the whole *residual* plane intersection. The alternate path first projects on pi/Y, not sigma.
 idx=0 if LITERAL else 1;v=cuts[0].resultant(cuts[1],idx).to_dict();assert v
 assert all(k[idx]==0 for k in v)
 zz=Z([int(v.get((0,i)if idx==0 else(i,0),0))for i in range(1+max(k[1-idx]for k in v))]);M=getu(zz);assert M.degree()==zz.degree()
 total=0;fac=[]
 for h,e in M.factor()[1]:
  E=so.oldf.openfield(h,p);P=FF(E);r=so.oldf.coord(E,h,p);a=P.zero()
  for w in cuts:
   dd=w.to_dict();ds0=w.degrees();ps=[r**j for j in range(ds0[1-idx]+1)]
   b=[E(0)]*(ds0[idx]+1)
   for k,c in dd.items():b[k[idx]]+=ps[k[1-idx]]*E(int(c)%p)
   a=a.gcd(P(b))
  assert not a.is_zero()
  n=sum(f.degree()for f,m in a.factor()[1]);total+=h.degree()*n;fac.append((h.degree(),n))
 assert total==sum(K.n for K,s,y in rs)
 for K,s,y in rs:
  assert all(evalat(w,K,s,y).is_zero()for w in cuts)
 distinct([(K,z0,(0,1,2),s,y)for K,s,y in rs])
 print('complete independent residue-centre census',geo,'project on',('partner'if idx==0 else'sigma'),'projection degree',zz.degree(),'component (degree, distinct partners)',sorted(fac),'absolute joint points',total,'original-field pieces',sorted(K.n for K,s,y in rs),flush=True)
 return rs
def finite(ds):
 l1(ds)
 for geo,data,B in [('C',ds,33),('shared',weight(ds),38)]:
  rs=centres(geo,data);assert len(rs)==(5 if geo=='C'else 11)
  for K,s,y in rs:
   if geo=='C'and((y-s+1)%K.f).is_zero():print('conic point on already-paid L1',K.n,flush=True);continue
   dt={n:(B,ta(d,s,y,K,B))for n,d in data};assert solve(K,dt,geo+' '+str(K.f)[:68],maxlevel=6)
 print('positive valuation with both ratio invariants integral: every residue and lifted tangent closed',flush=True)
def infinity(ds):
 dm=[]
 for n,d in ds:
  m=max(j+k for i,j,k in d);dm.append((n,{(int(i),int(j),int(m-j-k)):a for(i,j,k),a in d.items()}))
 w=dm[0][1];h=Z([int(w.get((0,i,0),0))for i in range(19)]);assert h.degree()==18 and int(h[18])%p;ww=polys(h);assert sorted((f.degree(),m)for f,m in ww)==[(1,6),(1,6),(2,3)]
 for f,m in ww:
  if f==Z([-1,2]):continue
  K=NF(f);r=Q([0,1])%K.f;B=35;dt={n:(B,ta(d,r,z0,K,B))for n,d in dm};assert solve(K,dt,'ratio infinity '+str(f),maxlevel=5)
 # At a=1/2 write a=1/2+2l+h. First rescale h=t^2 Y, earning exact minima on the full original input polynomials.
 A=ZZ.get(('t','l','h'));t,l,h=A.gens();hs=[];g=Z([]);gg=F([],p)
 for (n,d),(nn,hom)in zip(ds,dm):
  assert n==nn
  m=max(j+k for i,j,k in d);v=A.from_dict({(i,j,k):a*2**(m-j)for(i,j,k),a in hom.items()}).compose(t,1+4*l+2*h,l);v=v//v.content();d0=v.to_dict();s0=min(i+2*k for i,j,k in d0);d1={(int(i+2*k-s0),int(j),int(k)):a for(i,j,k),a in d0.items()};hs.append((n,d1));L=Z([int(d1.get((0,0,k),0))for k in range(1+max(k for i,j,k in d1))]);g=g.gcd(L);gg=gg.gcd(getu(L))
  if n=='S':
   assert s0==12 and L.degree()==6 and int(L[0])%p and int(L[6])%p
   front=[(2*j,0,6-j)for j in range(7)]
   assert all(int(d0.get(k,0))%p for k in front) and all(any(all(v<=u for v,u in zip(b,k))for b in front)for k in d0)
   # Even the exceptional h=0 gives an original unit after dividing S(t,l,0) by t^12.
   assert min(i for i,j,k in d0 if k==0)==12 and int(d0.get((12,0,0),0))%p
   x=Z([0,1]);H=(x*x+60*x-5040)*(x-56)**2*(x+126)**2;f,r0=divmod(L,H);assert r0.is_zero()and f.degree()==0 and int(f[0])%p
 assert g.degree()==6 and gg.degree()==6;fs=polys(g);gh=getu(g);assert gh.degree()==6 and gh*gg[6]==gg*gh[6]
 assert sorted((r.degree(),m)for r,m in fs)==[(1,2),(1,2),(2,1)]
 for f,m in fs:
  B=35;K=NF(f);r=Q([0,1])%K.f;dt={n:(B,ta(d,z0,r,K,B))for n,d in hs};assert solve(K,dt,'ratio infinity half '+str(f),maxlevel=5)
 print('positive valuation at ratio infinity: all three projective first-field factors, both weights and every directional lift closed',flush=True)
def main():
 d=prepare(LITERAL);print('literal reversed-coordinate sources'if LITERAL else'original integer sources',flush=True)
 if '--infinity-only'not in sys.argv:finite(d)
 if '--finite-only'not in sys.argv:infinity(d)
 if not any(s in sys.argv for s in('--infinity-only','--finite-only')):print('all positive p-adic valuations of a strict width-ten order-eight diagonal excluded',flush=True)
if __name__=='__main__':main()
