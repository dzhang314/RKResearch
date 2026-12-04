"""A right inverse of the actual normalized commutator/defect matrix over each
whole diagonal fibre. Works even when the diagonal quotient is not a field."""
from pathlib import Path
from itertools import permutations
import sys,os,ast,re,json
from flint import nmod_poly as F
ROOT=Path(os.environ.get('RK_RATIO_LEAN',Path(__file__).resolve().parents[2]/'lean/RKCert/ReviewedNative'))
INPUT=Path(os.environ.get('RK_GUARD_RATIO_LEAN',ROOT))
slots=['g','t','a','x','adj','m20','m30','m31','m32','m40','m41','m42','m43']
class E:
 __slots__=('tag','args')
 def __init__(self,tag,*args):self.tag=tag;self.args=args
 def __eq__(self,y):return isinstance(y,E) and self.tag==y.tag and self.args==y.args
 def __add__(x,y):
  y=asE(y)
  if x==zero:return y
  if y==zero:return x
  return E('add',x,y)
 __radd__=__add__
 def __neg__(x):return zero-x if x!=zero else zero
 def __sub__(x,y):
  y=asE(y)
  if y==zero:return x
  if x==y:return zero
  return E('sub',x,y)
 def __mul__(x,y):
  y=asE(y)
  if x==zero or y==zero:return zero
  if x==one:return y
  if y==one:return x
  return E('mul',x,y)
 __rmul__=__mul__
 def value(e,vs):
  if e.tag=='const':return vs[0]*0+e.args[0]
  if e.tag=='var':return vs[e.args[0]]
  a,b=(t.value(vs)for t in e.args)
  return {'mul':lambda:a*b,'sub':lambda:a-b,'add':lambda:a+b}[e.tag]()
 def lean(e):
  if e.tag in ('var','const'):return '(.'+e.tag+' '+str(e.args[0])+')'
  return '(.'+e.tag+' '+e.args[0].lean()+' '+e.args[1].lean()+')'
 def norm(e,vs):
  if e.tag=='var':return vs[e.args[0]]
  if e.tag=='const':return abs(e.args[0])
  a,b=(t.norm(vs)for t in e.args);return a*b if e.tag=='mul' else a+b
def asE(x):return x if isinstance(x,E)else E('const',x)
zero=asE(0);one=asE(1)
def forms():
 x=[E('var',j)for j in range(13)];g,t,a,z,adj,m20,m30,m31,m32,m40,m41,m42,m43=x
 N=[[],[t],[m20,adj],[m30,m31,m32],[m40,m41,m42,m43]]
 c=[g,g+t,g+2*t,a,z];N=[s+[zero]*(5-len(s))for s in N]
 # Strict triangularity removes all upper and diagonal entries of N.
 # T=CJ-JC-J^2 for J=N+g I.
 T=[[((c[i]-c[j]-2*g)*N[i][j]-sum((N[i][k]*N[k][j]for k in range(5)),zero)
      -(g*g if i==j else zero))for j in range(5)]for i in range(5)]
 z0=[one]*5;z1=c;z2=[ci*ci for ci in c]
 def n(v):return [sum((N[i][j]*v[j]for j in range(5)),zero)for i in range(5)]
 z3=n(n(z0));nc=n(c);delta=[2*(nci+g*ci)-ci*ci for nci,ci in zip(nc,c)]
 M=[[sum((s*z[j]for j,s in enumerate(T[i])),zero)for z in (z0,z1,z2,z3)]+[delta[i]*delta[i]]for i in range(5)]
 return M
def data(p,k):return ast.literal_eval(re.search(r'^def '+k+r' : ZP\s*:=\s*(.*)$',p.read_text(),re.M)[1])
def determinant(M,D):
 n=len(M);p=D.modulus();s=F([],p)
 for perm in permutations(range(n)):
  k=F([1],p)
  for i,j in enumerate(perm):k=(k*M[i][j])%D
  inv=sum(a>b for i,a in enumerate(perm)for b in perm[i+1:]);s+=(-k if inv%2 else k)
 return s%D
def make(u,dst,p=1009,write=True):
 n=['One','Two'][u-1]
 def fp(z):return F([int(k)%p for k in z],p)
 D=fp(data(ROOT/f'SDIRK8SingularProjection{n}Data.lean','diagonal'));g=fp([0,1]);db={}
 def load(k,file,definition):db[k]=fp(data(INPUT/f'SDIRK8Guarded{n}{file}.lean',definition))
 db['g']=g;load('a','ClockA','aResidue');load('x','ClockX','xResidue')
 for k in ['t','adj','m20','m30','m31','m32']:load(k,'RegularData',k+'Res')
 for k in ['m40','m41','m42','m43']:load(k,'LateData',k+'Res')
 vs=[db[k]for k in slots];ts=forms();M=[[e.value(vs)%D for e in row]for row in ts]
 det=determinant(M,D);G,I,_=det.xgcd(D);assert G==1
 W=[]
 for j in range(5):
  W.append([])
  for i in range(5):
   co=determinant([[M[k][l]for l in range(5)if l!=j]for k in range(5)if k!=i],D)
   if (i+j)%2:co=-co
   W[j].append((co*I)%D)
 for i in range(5):
  for j in range(5):
   delta=fp([int(i==j)])
   assert sum((M[i][k]*W[k][j]for k in range(5)),fp([]))%D==delta
   assert sum((W[i][k]*M[k][j]for k in range(5)),fp([]))%D==delta
 if write:
  dump=lambda M:[[[int(z)for z in f]for f in row]for row in M]
  (dst/f'phase{u}.json').write_text(json.dumps(dict(p=p,degree=D.degree(),M=dump(M),W=dump(W)),separators=(',',':'))+'\n')
 print('phase',u,'degree',D.degree(),'actual 5x5 square has a polynomial inverse, MW=WM=I, 50 exact dot products')
 return D,vs,ts,M,W
if __name__=='__main__':
 for u in (1,2):make(u,Path(sys.argv[1]))
