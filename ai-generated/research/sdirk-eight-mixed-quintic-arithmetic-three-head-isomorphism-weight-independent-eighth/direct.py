"""Direct cross slopes and three-head det from independent literal stage grids at p=1783."""
from iso import *
from importlib.util import spec_from_file_location,module_from_spec
from literal import vectors
from iso_receipt import finish
def module(name,path):
 sp=spec_from_file_location(name,path);a=module_from_spec(sp);sp.loader.exec_module(a);return a
gh=module('ghost_direct_sections',parent/'direct.py')
fr=module('free_direct_sections',parent.parent/'sdirk-eight-mixed-quintic-regular-arithmetic-free-head-weight-independent-eighth'/'direct.py')
def independent(p,v,u):
 from flint import nmod_mpoly_ctx
 iv=lambda z:pow(int(z)%p,-1,p);C=NP([-iv(20),3*iv(5),-3*iv(2),1],p);L=NP([iv(70),-2*iv(7),9*iv(7),-2,1],p);A,B=(2+2*v)%p,(3+4*v)%p
 def val(g,s):
  a,b,cs=g*A%p,g*B%p,g*s%p;term=(1-g)%p;prev=(term-g*u)%p;e=(s-A)*(s-B);c=(s-2+2*v)*(s*s-(6+8*v)*s+(237+380*v)*iv(17))%p
  H=NP([A*B,-A-B-A*B,1+(A+B)*iv(2),-iv(3)],p)*iv(-4*iv(3)+2*(A+B)-2*A*B)
  if len({a,b,cs,term,prev})!=5 or not int(H(s)) or not c:return
  aa,bb=int(L(a)),int(L(b));la=((B-s)*aa*iv(H(A))+(s-A)*bb*iv(H(B)))*iv(B-A)%p
  if not (int(L(cs))-la*int(H(s)))%p:return
  # Row determinant in the physical basis XL,L,C, divided by paid gaps; no symbolic K input.
  K=((s-B)*int(C(a))*bb*int(L(cs))-(s-A)*int(C(b))*aa*int(L(cs))+(B-A)*aa*bb*int(C(cs)))*iv(g*g*e)%p
  ys=[];qq=[];jj=[]
  for y in range(p):
   if g*y%p in (a,b,cs,term,prev):continue
   _,qy,_,j,_,_=vectors(p,v,u,g,s,y,True);ys.append(y);qq.append(qy);jj.append(j)
   if len(ys)==5:break
  qy=gh.ip(ys,qq,2,p);jy=gh.ip(ys,jj,1,p);P=gh.fixed(qy,jy,2,1,p)*iv(c)%p
  return P,K
 sx=[];outs=[[],[]];grades=(4,9)
 for s in range(p):
  gx=[];vs=[]
  for g in range(1,25):
   t=val(g,s)
   if t is not None:gx.append(g);vs.append(t)
   if len(gx)==12:break
  if len(gx)!=12:continue
  for j,grade in enumerate(grades):outs[j].append(gh.ip(gx,[a[j] for a in vs],grade,p))
  sx.append(s)
  if len(sx)==7:break
 assert len(sx)==7;ctx=nmod_mpoly_ctx.get(('U','s'),p);obj=[]
 for fs,n in zip(outs,grades):
  terms={}
  for i in range(n+1):
   z=gh.ip(sx,[int(s[i]) for s in fs],3,p)
   for j,e in enumerate(z.coeffs()):terms[n-i,j]=int(e)
  t=ctx.from_dict(terms);assert t.degrees()==(n,3);obj.append(t)
 print('independent shape/cross interpolation with holdouts: 7 fourths, 12 diagonals, 5 literal fifth-tap samples at each',flush=True)
 return obj
def run():
 p,v,u=GP[0];a,_=fr.build();cuts=independent(p,v,u);globaltests((a,cuts),p,v,u)
 locals(gh.planes,vectors,lambda p,v,u,g,s,y:vectors(p,v,u,g,s,y,True)[2:]);finish(True)
 print('all 18 finite source pairs and 2 full projected height receipts rebuilt without symbolically reduced planes or slopes',flush=True)
if __name__=='__main__':run()
