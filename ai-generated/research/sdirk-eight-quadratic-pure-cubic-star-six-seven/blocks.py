from head import *
from flint import fmpq_poly as P
zero=P([]);one=P([1]);T=P([0,1])
def strip(f):
 e={k[3] for k in f.to_dict()}
 assert len(e)==1 and all(k[4]==0 for k in f.to_dict())
 return f if e=={0} else red(f*v/2)
def tu(f):
 f=strip(f);assert f.degrees()[:2]==(0,0)
 return P([f.to_dict().get((0,0,j,0,0),0) for j in range(f.degrees()[2]+1)])
def sco(f):
 f=strip(f)
 return [tu(op(f,1,j)) if op(f,1,j) else zero for j in range(f.degrees()[1]+1)]
def ring(n):
 def trim(q):
  while q and not q[-1]:q.pop()
  return q
 def den(q):
  d,x,_=q.xgcd(n);assert d==one;return x%n
 def mon(q):
  q=trim([z%n for z in q]);return [(z*den(q[-1]))%n for z in q] if q else []
 def div(q,f):
  q=trim([z%n for z in q]);f=mon(f)
  while q and len(q)>=len(f):
   c=q[-1];k=len(q)-len(f)
   for j,b in enumerate(f):q[k+j]=(q[k+j]-c*b)%n
   q=trim(q)
  return q
 def gc(q,f):
  q,f=trim([z%n for z in q]),trim([z%n for z in f])
  while f:q,f=f,div(q,f)
  return mon(q)
 return gc
@lru_cache(None)
def cuts(mode):
 f,u,nt,dt=branches(mode);f,u=map(strip,(f,u));nn=tu(ress(f,u,1));ff=nn.factor()[1]
 A,B,ha,hb,H,D,S,L,F,dd,P2,M,MT,U,Pa,F2,St=buildall();bot=op(Pa,0,1);d0=ev(op(Pa,0,0),1,O)
 assert tu(bot).gcd(tu(d0))==one
 guards=[('H4',H),('S(s)',ev(S,0,s)),('S(y)',evalratio(S,nt,dt)),('q=x',s-g),('y=s',nt-s*dt),('y=t',nt-g*dt),('yden',dt),('t+1',g+1)]
 for n,mul in ff:
  n=n/n.leading_coefficient();d=n.degree()
  if d in (119,40):continue
  if (tu(dt)%n)==0:print('source exact zero clock denominator',mode,d,mul,flush=True);continue
  gc=ring(n);gg=gc(sco(f),sco(u));assert gg
  dl=len(gg)-1
  labels=[]
  if dl:
   for lab,pp in guards:
    hh=gc(gg,sco(pp))
    if len(hh)==len(gg):labels.append(lab)
   assert labels,(mode,d,dl)
  else:labels=['no finite common s (including degree drops)']
  print('original block eliminated',mode,d,mul,'genuine s-gcd degree',dl,labels,flush=True)
 n=next(f for f,e in ff if f.degree()==(119 if mode=='gap' else 40))
 return n/n.leading_coefficient()
if __name__=='__main__':
 for m in ('gap','contact'):cuts(m)
