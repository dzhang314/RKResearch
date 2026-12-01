from paths import src,st
from types import FunctionType
from flint import nmod_poly,nmod_mpoly_ctx
from contextlib import redirect_stdout
from io import StringIO
import sys

def run(tail):
 sys.path.insert(0,src('arithmetic-ordinary-arith8-closed'))
 import check_arithmetic8_closed as q
 import regular_model
 p=1009;modT=285;V=nmod_mpoly_ctx.get(('r','g','s','y'),p)
 cv=lambda f:q.mod2(f,p,modT,V)
 a,b=map(cv,q.project()[0])
 G,_,a0,b0,_,Lr,*_=q.model()[2]
 R0=q.asg(a.resultant(b,0),p); u=nmod_poly([0,1],p)
 R,ee=divmod(R0,u**171*q.asg(cv(b0),p)**126);assert not ee and R.degree()==3721
 N=q.asg(cv(a0).resultant(cv(Lr),0),p);U,e=divmod(R,N*N);assert not e and U.degree()==3697
 lift=lambda f:regular_model.C.from_dict({(0,0,i,0,0):regular_model.Q(int(z)) for i,z in enumerate(f.coeffs())})
 acc=[]
 def bridge(K,W,g,r,s,y,cs):
  X=W.gen();a,b=2+2*K(285),3+4*K(285)
  assert W(cs).degree()==4
  acc.append((K.degree(),tail('arithmetic',K,W,g,r,W(cs),(X-g*a)*(X-g*b),(X-g*s)*(X-g*y))));return 1
 local=FunctionType(q.local.__code__,dict(q.local.__globals__,late=bridge))
 with redirect_stdout(StringIO()) as buf:local(*(lift(f) for f in (R,N,U)))
 for l,v in acc:print('arithmetic sixth',l,v,flush=True)
if __name__=='__main__':
 import importlib.util
 sp=importlib.util.spec_from_file_location('independentNodal',st/'direct.py');m=importlib.util.module_from_spec(sp);sp.loader.exec_module(m)
 run(m.nod)
