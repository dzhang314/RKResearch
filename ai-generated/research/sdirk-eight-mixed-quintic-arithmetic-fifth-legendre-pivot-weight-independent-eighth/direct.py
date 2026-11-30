"""Literal independent fifth calibration and ordinary cardinal integrals at the actual sites."""
from fifthpivot import *
from importlib.util import spec_from_file_location,module_from_spec
from pivot_receipts import finish
def mod(name,path):
 s=spec_from_file_location(name,path);x=module_from_spec(s);s.loader.exec_module(x);return x
di=mod('threehead_independent',prev/'direct.py')
def direct_cut(p,v,u):
 from flint import nmod_mpoly_ctx
 iv=lambda a:pow(int(a)%p,-1,p);Z=NP([0,1],p);A,B=(2+2*v)%p,(3+4*v)%p;m=(1+6*v)*iv(2)%p;ha=(A-1)*iv(2)%p;hb=(B-1-m)*iv(2)%p;k=(1+2*u-u*u)%p
 H=NP([A*B,-A-B-A*B,1+(A+B)*iv(2),-iv(3)],p)*iv(-4*iv(3)+2*(A+B)-2*A*B);leg=NP([iv(70),-2*iv(7),9*iv(7),-2,1],p);gx=list(range(1,14));height=[]
 def line(g):return interp((A,B),(int(leg(g*A))*iv(ha),int(leg(g*B))*iv(hb)),p)
 for g in gx:
  c,x=(1-(1+u)*g)%p,(1-g)%p;l=line(g);height.append(g*(k*int(l(c*iv(g)%p))*int(leg(x))-2*int(l(x*iv(g)%p))*int(leg(c)))%p)
 h=di.gh.ip(gx,height,9,p);assert h.degree()==9;p9=NP(list(reversed(h.coeffs())),p)
 def val(g,s):
  a,b,cs=g*A%p,g*B%p,g*s%p;term=(1-g)%p;prev=(term-g*u)%p;c=(s-2+2*v)*(s*s-(6+8*v)*s+(237+380*v)*iv(17))%p;hs=int(H(s))
  if len({a,b,cs,term,prev})!=5 or not hs or not c:return
  l=line(g);d=(int(leg(cs))-int(l(s))*hs)*iv((s-A)*(s-B))%p
  if not d:return
  ys=[];qs=[];vs=[]
  for y in range(p):
   if g*y%p in (a,b,cs,term,prev):continue
   _,q,H5,j,dd,_=di.vectors(p,v,u,g,s,y,True);assert dd==d;v0=(j*int(leg(g*y))-int(l(y))*H5)*iv((y-A)*(y-B))%p;ys.append(y);qs.append(q);vs.append(v0)
   if len(ys)==6:break
  q,dy=[di.gh.ip(ys,a,b,p) for a,b in ((qs,2),(vs,3))];return (di.gh.fixed(q,dy,2,3,p)*iv(d*d*c)%p,*[int(q(x)) for x in (A,B,s)])
 sx=[];cur=[[] for _ in range(4)]
 for s in range(p):
  gs=[];vals=[]
  for g in range(1,30):
   q=val(g,s)
   if q is not None:gs.append(g);vals.append(q)
   if len(gs)==16:break
  if len(gs)==16:
   sx.append(s)
   for i,deg in enumerate((12,4,4,4)):cur[i].append(di.gh.ip(gs,[z[i] for z in vals],deg,p))
  if len(sx)==7:break
 assert len(sx)==7;o=nmod_mpoly_ctx.get(('U','s'),p);cuts=[]
 for row,ng,ns in zip(cur,(12,4,4,4),(3,2,2,2)):
  cc={}
  for i in range(ng+1):
   e=di.gh.ip(sx,[int(r[i]) for r in row],ns,p)
   for j,v in enumerate(e.coeffs()):cc[ng-i,j]=int(v)
  lc=o.from_dict(cc);assert lc.degrees()==(ng,ns);cuts.append(lc)
 print('direct true graph: 7 fourths, 16 diagonals, 6 fifths each, plus 13 terminal profile evaluations and all three early fifth-clock collisions, all with holdouts',flush=True)
 return cuts[0],p9,cuts[1:]
def run():
 p,v,u=GPL[0];planes,_=di.fr.build();cut,pn,edges=direct_cut(p,v,u);gtest(p,v,u,planes,cut,pn,edges)
 cells(di.gh.planes,di.vectors,lambda p,v,u,g,s,y:di.vectors(p,v,u,g,s,y,True)[2:],True);finish(True);print('both exact full clock-plane residues, four direct original cardinal integrals per matched fifth, and all 34 overlapping gates reproduced',flush=True)
if __name__=='__main__':run()
