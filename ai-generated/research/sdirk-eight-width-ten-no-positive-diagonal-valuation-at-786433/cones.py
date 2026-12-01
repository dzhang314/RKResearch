"""Integral centre lifts in the positive-diagonal fibre. All relative imports pin sibling packet locations."""
from pathlib import Path
import sys
THIS=Path(__file__).resolve().parent
NEG=THIS.parent/'sdirk-eight-width-ten-no-negative-diagonal-valuation-at-786433'
sys.path.insert(0,str(NEG))
from directions import *
from fibres import resultant,interpolate
from itertools import combinations
from math import lcm
LITERAL='--literal' in sys.argv
def perm(dt,pp):
 return {n:(c,{tuple(j[i]for i in pp):x for j,x in d.items()})for n,(c,d)in dt.items()}
def flex(K,dt):
 for pp in ((0,1,2),(1,0,2),(2,1,0),(0,2,1),(1,2,0),(2,0,1)):
  ww={n:(c,{tuple(j[i]for i in pp):x for j,x in d.items()})for n,(c,d)in dt.items()}
  try:s=cone(K,ww)
  except (AssertionError,StopIteration,ValueError):continue
  print('usable projective coordinate order',pp,flush=True)
  return ww,s
 raise RuntimeError('all six charts need non-single-root branch or rank>1')
def coeffs(t,K,r):
 d=t.to_dict();m=t.degrees();rw=K.mon(r,0,m[0]);a=[z0 for _ in range(m[1]+1)]
 for(i,j),v in d.items():a[j]+=int(v)*rw[i]
 return a
def univ(t):
 d=t.to_dict();return Z([int(d.get((i,0),0))for i in range(t.degrees()[0]+1)])
def factors(K,r,G,c=1):
 # G(z)=sum q_i(r) z^i, mod f(r); separate by theta=r+c z.
 C=ZZ.get(('x','r'));x,s=C.gens();M=len(G)-1
 den=lcm(*(int(v.denom())for v in G));H=sum((sum(int(den*v[j])*s**j for j in range(v.degree()+1))*(x-s)**i*c**(M-i)for i,v in enumerate(G)),C.constant(0));f=K.f.numer();F0=sum(int(a)*s**i for i,a in enumerate(f));h=univ(F0.resultant(H,1));assert not h.is_zero()
 out=[]
 for a,m in h.factor()[1]:
  K0=NF(a);X=Q([0,1])%K0.f;g0=coeffs(H,K0,X);b=K0.gcd([Q([int(v)])for v in f],g0)
  if len(b)!=2:return []
  r0=-b[0];q0=(X-r0)/c;out.append((a,r0,q0,m))
 return out
def _ta(d,r,q,K,B):
 # Taylor polynomial in t=gamma, y=pi−q, z=sigma−r.
 z=Q([0,1])%K.f;cd={}
 for(i,j,k),v in d.items():
  if i<=B:cd.setdefault((int(i),int(k)),{})[int(j)]=int(v)
 ra=K.mon(q,0,max(k for i,k in cd));out={}
 for (t,j),cs in cd.items():
  a=Q([cs.get(i,0)for i in range(1+max(cs))]);f0=1
  for l in range(B-t+1):
   v=a/f0;v=v%K.f if z==r else (Q([v(r[0])]) if r.degree()<=0 else convert(v,r,K))
   if not v.is_zero():
    for k in range(min(B-t-l,j)+1):
     key=t,k,l;out[key]=out.get(key,z0)+K.m(v,ra[j-k])*comb(j,k)
   a=a.derivative();f0*=l+1
   if a.is_zero():break
 return {k:v for k,v in out.items()if not v.is_zero()}

def ta(d,r,q,K,B):
 if LITERAL:
  w=_ta({(i,k,j):v for(i,j,k),v in d.items()},q,r,K,B)
  return {(i,k,j):v for(i,j,k),v in w.items()}
 return _ta(d,r,q,K,B)
def trimv(x):
 while x and x[-1].is_zero():x.pop()
 return x
def affine(ws,K,P):
 # The first projected variable is x. A generic search only finds a nonzero pair; uniqueness after interpolation uses a proven cap.
 def trim(a):
  while a and a[-1].is_zero():a.pop()
  return a
 ps=[(n,trim([P([sum((c for(i,j),c in q.items()if i==k and j==l),K(0))for k in range(max((i for i,j in q),default=-1)+1)])for l in range(max((j for i,j in q),default=-1)+1)])) for n,q in ws];ps=[(n,w)for n,w in ps if w]
 if not ps:return 'whole plane'
 # constant in z possibly a usable projection
 fixed=next((a[0]for nm,a in ps if len(a)==1),None)
 if fixed is None:
  for (na,a),(nb,b)in combinations(ps,2):
   m,n=len(a)-1,len(b)-1;d=max(i+r.degree()for i,r in enumerate(a));e=max(i+r.degree()for i,r in enumerate(b));cap=d*n+e*m-n*m
   def at(j):return resultant(P([z(j)for z in a]),P([z(j)for z in b]),K,m,n)
   if not any(not at(j).is_zero()for j in (0,1,53,103,273)):continue
   s0=29 if LITERAL else 0;fixed=interpolate(s0,[at(j+s0)for j in range(cap+1)],P,K);assert not fixed.is_zero()and fixed(1319)==at(1319);break
 if fixed is None:return 'common curve or unlucky search'
 if fixed.degree()==0:return []
 y=reduce(lambda a,b:a*b,[a for a,m in fixed.factor_squarefree()[1]],P.one());live=[(y,[])]
 for name,z in ps:
  v=[]
  for f,g in live:v.extend((h,r)for h,r in split(g,z,f)if len(r)!=1)
  live=v
  if not live:break
 return live
def rootsK(K,ls):
 g=K.gcd([],ls);R=Q([0,1])%K.f
 if len(g)<2:return []
 if len(g)==2:return [(K,R,-g[0])]
 for c in(1,2,3,5,7,11,13):
  h=factors(K,R,g,c)
  if h:return [(NF(f),r,y)for f,r,y,m in h]
 raise AssertionError('no separating linear form')
def change0(v,r,J):
 if r.degree()<=0:return Q([v(r[0])])
 if r==Q([0,1])%J.f:return v%J.f
 return convert(v,r,J)
def tofield(w,r,J):
 if all(c.degree()<=0 for B,g in w.values()for c in g.values()):return w
 fs={}
 for n,(D,a)in w.items():fs[n]=D,{k:change0(c,r,J)for k,c in a.items()}
 return fs
def normw(v,K,r0=None):
 return F(list(map(int,v.numer())),p)*pow(int(v.denom()),-1,p)
def rf(K,wu):
 M=ZZ.get(('y','z','r'));pols=[];Bs=[];Zr=Q([0,1])%K.f
 for n,ws in wu:
  xs={}
  for(i,j),v in ws.items():
   if not v.is_zero():xs[i,j]=v
  if not xs:continue
  den=lcm(*(int(v.denom())for v in xs.values()));P=M.from_dict({(int(i),int(j),int(k)):int(c*den) for(i,j),v in xs.items()for k,c in enumerate(v)if c})
  if P.degrees()[1]==0:Bs.append(P)
  pols.append((n,P))
 def cf(t):
  cs={};md=t.degrees()[0]
  for (a,b,r),v in t.to_dict().items():assert not b;cs.setdefault(int(a),{})[int(r)]=int(v)
  return [Q([cs.get(i,{}).get(j,0)for j in range(max(cs.get(i,{}),default=-1)+1)])%K.f for i in range(md+1)]
 x=[]
 for z in Bs:x=K.gcd(x,cf(z))
 if x:return x
 for (na,a),(nb,b)in combinations(pols,2):
  if a.degrees()[1]*b.degrees()[0]+b.degrees()[1]*a.degrees()[0]>900:continue
  w=a.resultant(b,1)
  if not w.is_zero():x=K.gcd(x,cf(w))
  if x:break
 if not x:raise ValueError('affine original cone curve')
 return x
def getdirs(K,dt):
 gr=groups(dt);con=[(n,{(j,k):v for(i,j,k),v in w.items()})for n,(d,w)in gr.items()];pr=rf(K,con);ps=[];rt0=Q([0,1])%K.f
 for J,r,y in rootsK(K,pr):
  z0s=[]
  for n,W in con:
   co=[];ps0=J.mon(y,0,max((j for j,k in W),default=0))
   for(j,k),v in W.items():
    co.extend([z0]*max(0,k+1-len(co)));co[k]+=J.m(change0(v,r,J),ps0[j])
   z0s=J.gcd(z0s,co)
  assert z0s,'vertical affine curve'
  for I,s,z in rootsK(J,z0s):ps.append((I,change0(r,s,I),(0,1,2),change0(y,s,I),z))
 # t=0, y=1 alongside [0:0:1].
 gg=[];end=True
 for name,(m,w)in gr.items():
  gg=K.gcd(gg,[w.get((0,m-j,j),z0)for j in range(m+1)]);end&=w.get((0,0,m),z0).is_zero()
 assert gg,'entire t=0 divisor'
 for J,r,z in rootsK(K,gg):ps.append((J,r,(1,0,2),z0,z))
 if end:ps.append((K,rt0,(2,0,1),z0,z0))
 return ps
def count(K,dt):
 gr=groups(dt);mf=normw(K.f,K);assert mf.degree()==K.n and mf.gcd(mf.derivative()).is_one();tot=0
 for h,e in mf.factor()[1]:
  E=so.oldf.openfield(h,p);P=FF(E);ld=[];h0=P.zero();end=True
  for n,(m,w)in gr.items():
   q={tuple(k):K.reduce(c,h,p,E)for k,c in w.items()};q={k:v for k,v in q.items()if not v.is_zero()};ld.append((n,q))
   b0=P([q.get((0,m-i,i),E(0))for i in range(m+1)]);h0=h0.gcd(b0);end&=b0.degree()<m
  assert not h0.is_zero()
  c=reduce(lambda a,b:a+b,[f.degree()for f,m in h0.factor()[1]],int(end));aff=affine([(n,{((k,j) if LITERAL else (j,k)):v for(i,j,k),v in q.items()})for n,q in ld],E,P)
  assert not isinstance(aff,str),aff
  for a,gg in aff:
   assert len(gg)>=2
   for f,g in split(gg,[(j+1)*q for j,q in enumerate(gg[1:])],a):c+=f.degree()*(len(gg)-len(g))
  tot+=h.degree()*c
 return tot
def charpoly(K,v):
 M=ZZ.get(('L','r'));t,r=M.gens();a=sum(int(d)*r**j for j,d in enumerate(K.f.numer()));b=int(v.denom())*t-sum(int(d)*r**j for j,d in enumerate(v.numer()));q=univ(a.resultant(b,1));q=q//q.content();return q
def distinct(fs):
 # compare affine decoded residue-centres in each disjoint chart simultaneously over all embeddings
 for perm0 in {(pp)for I,r,pp,a,b in fs}:
  ns=[t for t in fs if t[2]==perm0]
  if not ns:continue
  ok=False
  for q,e in((1,3),(5,11),(17,29),(61,89)):
   z=F([1],p);d=0
   for I,r,pp,x,y in ns:
    m=normw(I.f,I);assert m.degree()==I.n and m.gcd(m.derivative()).is_one()
    assert all(int(w.denom())%p for w in (r,x,y));h=charpoly(I,r+q*x+e*y);d+=I.n;z*=F(list(map(int,h)),p)
   if z.degree()==d and z.gcd(z.derivative()).is_one():ok=True;break
  assert ok,'residue reference collisions'
def solve(K,dt,tag,level=0,maxlevel=6):
 print('node',tag,level,'field',K.n,'orders',[(n,m)for n,(m,w)in groups(dt).items()][:2],flush=True)
 try:
  fs,ls=flex(K,dt)
 except (StopIteration,AssertionError,ValueError,RuntimeError):ls=None
 if ls is not None:
  if not ls:print('CLOSED by exact chart',tag,flush=True);return True
  a,b=ls[0];assert int(a.denom())%p and int(b.denom())%p
  if level>=maxlevel:print('OPEN recursion cap',tag);return False
  return solve(K,apply(K,fs,a,b),tag+'/f',level+1,maxlevel)
 try:ct=count(K,dt)
 except (AssertionError,ValueError)as ex:print('OPEN nonfinite or partially paid special cone',tag,repr(ex),flush=True);return False
 if ct==0:print('CLOSED by complete projective tangent',tag,flush=True);return True
 if level>=maxlevel:print('OPEN cap with actual tangent degree',ct,flush=True);return False
 dirs=getdirs(K,dt);checkdirections(K,dt,dirs);assert sum(I.n for I,*_ in dirs)==ct,(ct,[(I.n,pp,str(a)[:90],str(b)[:90])for I,r,pp,a,b in dirs]);distinct(dirs)
 out=[]
 for j,(I,r,pp,a,b)in enumerate(dirs):
  print('paid branch',tag,j,I.n,pp,str(a)[:80],str(b)[:80],flush=True);w=tofield(dt,r,I);out.append(solve(I,apply(I,perm(w,pp),a,b),tag+'/'+str(j),level+1,maxlevel))
 return all(out)

def checkdirections(K,dt,dirs):
 g=groups(dt)
 for J,r,pp,a,b in dirs:
  assert change0(K.f,r,J).is_zero()
  s=[z0]*3
  for i,c in zip(pp,(o,a,b)):s[i]=c
  m=max(d for d,w in g.values());P=[J.mon(x,0,m)for x in s]
  for _,w in g.values():
   v=sum((J.m(change0(c,r,J),J.m(P[0][i],J.m(P[1][j],P[2][k])))for(i,j,k),c in w.items()),z0);assert v.is_zero()
