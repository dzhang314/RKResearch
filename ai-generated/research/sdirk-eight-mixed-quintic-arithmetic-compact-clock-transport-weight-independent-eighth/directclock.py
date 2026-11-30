"""Full reduced bivariate clock planes recovered from scalar literal moments at arbitrary split places."""
from compact import p as finalprime
from boundary67 import fourth
from fourthbound import interp,NP,f,lru_cache
from importlib.util import spec_from_file_location,module_from_spec
from flint import nmod_mpoly_ctx
sp=spec_from_file_location('boundary_independent',fourth/'direct.py');direct=module_from_spec(sp);sp.loader.exec_module(direct);gh=direct.di.gh
@lru_cache(None)
def build(p,v,u):
 A,B=(2+2*v)%p,(3+4*v)%p;iv=lambda z:pow(int(z)%p,-1,p);L=NP([iv(70),-2*iv(7),9*iv(7),-2,1],p);H=NP([A*B,-A-B-A*B,1+(A+B)*iv(2),-iv(3)],p)*iv(-4*iv(3)+2*(A+B)-2*A*B);m=(1+6*v)*iv(2)%p;ha=(A-1)*iv(2)%p;hb=(B-1-m)*iv(2)%p;xx=[];ps=[]
 for g in range(1,p):
  c,x=(1-(1+u)*g)%p,(1-g)%p
  if len({g*A%p,g*B%p,c,x})!=4:continue
  l=interp((A,B),(int(L(g*A))*iv(ha),int(L(g*B))*iv(hb)),p)
  if all((int(L(g*t))-int(l(t))*int(H(t)))%p==0 for t in range(7)):continue
  a,b=gh.planes(p,v,u,g);xx.append(g);ps.append((a,b))
  if len(xx)==180:break
 assert len(xx)==180;ctx=nmod_mpoly_ctx.get(('U','s'),p);out=[]
 for index,ng,ns in ((0,140,41),(1,176,68)):
  ts={}
  for j in range(ns+1):
   q=gh.ip(xx,[int(row[index][j]) for row in ps],ng,p)
   for i,co in enumerate(q.coeffs()):ts[ng-i,j]=int(co)
  z=ctx.from_dict(ts);assert z.degrees()==(ng,ns);out.append(z)
 print('literal two complete planes at',p,'180 diagonals x 71 fourths x 21 prospective fifth-tap measurements with holdouts',flush=True);return out
