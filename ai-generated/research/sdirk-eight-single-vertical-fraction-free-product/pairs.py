"""Fraction-free physical linear solves on the entire reduced fibre, not one root."""
from pathlib import Path
from hashlib import sha256
from itertools import permutations,combinations
from math import prod
from flint import nmod_poly as Poly
import json,sys,os,re,ast
from importlib.util import spec_from_file_location,module_from_spec
R=Path(os.environ.get('RK_RESEARCH_DIR',Path(__file__).resolve().parent.parent))
L=Path(os.environ.get('RK_RATIO_LEAN',Path(__file__).resolve().parents[2]/'lean/RKCert/ReviewedNative'))
f=R/'scalar-fibre-complete-reduction/independent.py'
assert sha256(f.read_bytes()).hexdigest()=='49c3231088c64a01313c336fb9a3dceb7d704fc2e262130e95e488ab9f72a4c0'
spec=spec_from_file_location('earlier',f);earlier=module_from_spec(spec);spec.loader.exec_module(earlier); ArchivedScalar=earlier.S
def reducepoly(k):
 if not isinstance(k,Poly):
  k=Poly([k%p],p)if isinstance(k,int)else Poly([int(c)%p for c in k],p)
 return k%D if k.degree()>=D.degree()else k
class Fr:
 def __init__(self,n=0,d=1):
  if isinstance(n,Fr):self.n,self.d=n.n,n.d
  else:self.n,self.d=reducepoly(n),reducepoly(d)
 def __add__(self,z):
  z=Fr(z);return Fr(self.n*z.d+self.d*z.n,self.d*z.d)
 __radd__=__add__
 def __sub__(self,z):
  z=Fr(z);return Fr(self.n*z.d-self.d*z.n,self.d*z.d)
 def __rsub__(self,z):return Fr(z)-self
 def __mul__(self,z):
  z=Fr(z);return Fr(self.n*z.n,self.d*z.d)
 __rmul__=__mul__
 def __neg__(self):return Fr(-self.n,self.d)
 def __pow__(self,k):
  assert k>=0
  a=Fr(1);q=self
  while k:
   if k%2:a=a*q
   q=q*q;k//=2
  return a
def solve(a,b):
 """A*x=B gives (N_A D_B)*x=N_B D_A, no divisions and no pivot test."""
 a,b=map(Fr,(a,b));return Fr(b.n*a.d,a.n*b.d)
def determinant(m):
 n=len(m)
 if n==1:return m[0][0]
 return sum(((-1)**j*a*determinant([s[:j]+s[j+1:]for s in m[1:]])for j,a in enumerate(m[0])),Fr(0))
def cramer(M,B):
 d=determinant(M)
 return d,[solve(d,determinant([r[:j]+[v]+r[j+1:]for r,v in zip(M,B)]))for j in range(len(M))]
def grade(g,v,c,L):
 def n(y):return [sum((x*z for x,z in zip(r,y)),Fr(0))for r in L]
 def A(y):return [a+g*b for a,b in zip(n(y),y)]
 def C(y):return [a*b for a,b in zip(c,y)]
 def Y(y):return [a-g*b for a,b in zip(C(y),y)]
 def defect(y):return [a-b-z for a,b,z in zip(C(A(y)),A(C(y)),A(A(y)))]
 one=[Fr(1)]*len(c);d=[a-Fr(1,2)*b for a,b in zip(A(c),C(c))]
 s=3*v-2;k=4*v-(1+2*v-v*v)*(2-v)
 h=[2*s*(a-g*(1+v)*b)-2*k*z for a,b,z in zip(C(n(one)),n(one),n(n(one)))]
 return n,C,Y,defect,d,h
def phase(u,prime,export=None):
 global p,D
 p=prime;one=Poly([1],p)
 mods=json.loads((R/'sdirk-eight-depth-nine-no-vertical-ends/controls.json').read_text())
 D=Poly([j%p for j in next(r['field']for r in mods if r['kind']=='single' and r['u']==u)],p)
 # The actual ratio relation is certified natively in packet6.
 t=(L/f'SDIRK8SingleRatio{["One","Two"][u-1]}Relation.lean').read_text()
 def read(n):return reducepoly(ast.literal_eval(re.search('^def '+n+' : ZP := (.*)$',t,re.M)[1]))
 v=Fr(-read('ratioIntercept'),read('ratioSlope'));g=Fr([0,1]); uside=Fr(u)
 # The old literal-pencil code uses only +,-,*, integer constants and powers.
 earlier.S=Fr
 pencil=earlier.literal_pencil; h=lambda a:determinant(pencil(g,uside,v,a)[2])
 base=h(Fr(0)); slope=h(Fr(1))-base;a=solve(slope,-base)
 B,K,T=pencil(g,uside,v,a)
 # Retain homogeneous two-by-two cofactors, with no division by T00.
 rr=T[1][0];ss=T[0][1];t00=T[0][0]
 dc4=B[0][1]*t00-ss*B[0][0];dc5=B[1][0]*t00-rr*B[0][0]
 c4=1-solve(dc4,K[0][1]*t00-ss*K[0][0]);c5=1-solve(dc5,K[1][0]*t00-rr*K[0][0])
 z=g*v;beta=1+2*v-v*v;s=3*v-2;k=4*v-beta*(2-v);adj=solve(k,2*z*s)
 cl=[g,g+z,g+2*z];N=[[],[z],[2*z-adj,adj]]
 # Explicit controls some normalized signed-row presentations may still require.
 control=[s,adj]
 for clock in (a,c4):
  j=len(N);cl.append(clock);e=[Fr(1)]*len(cl)
  def experiment(row):
   n,C,Y,defop,d,H=grade(g,v,cl,N+[row])
   acts=[n(e)[-1]-Y(e)[-1],2*n(Y(Y(e)))[-1]-n(n(Y(e)))[-1]-Y(n(Y(e)))[-1],Y(d)[-1]-beta*n(d)[-1]]
   if j==4:acts.append(rr*n(H)[-1]-t00*(clock-a)*H[-1])
   return acts
  if j==4:control.append(grade(g,v,cl[:-1],N)[-1][-1])
  e0=experiment([0]*j)
  col=[[x-y for x,y in zip(experiment([int(i==l)for i in range(j)]),e0)]for l in range(j)]
  pivot,row=cramer(list(map(list,zip(*col))),[-x for x in e0]);control.extend([pivot,row[-1]]);N.append(row)
 n,C,Y,defop,d,H=grade(g,v,cl,N);cols=[defop(t)for t in ([Fr(1)]*5,cl,C(cl),n(n([Fr(1)]*5)))]
 separate=determinant(list(map(list,zip(*(cols+[[x*x for x in d]])))))
 late=[g*(2 if u==1 else 1),1-c5,1-c4,1-a,1-g*(1+2*v),1-g*(1+v),1-g]
 nodal=sum(((-1)**j*Fr(1,8-j)*prod(t)for j in range(8)for t in combinations(late,j)),Fr(0))
 # All preceding steps used only residue additions and products, no inverse or unit check.
 # A SINGLE modular Bezout witness can check both final numerators and signed-liveness controls.
 prefix=determinant(list(map(list,zip(*(r[:4]for r in cols)))))
 extra=[Fr(read('ratioSlope')),g,v,v-1,v-2,slope,determinant(B),t00,dc4,dc5,k,prefix]
 assert len(control)+len(extra)+2==21
 cn=prod((x.n for x in control),start=one)%D;both=(separate.n*nodal.n)%D
 small=(cn*both)%D
 full=(small*prod((x.n for x in extra),start=one))%D
 gcd,U,V=full.xgcd(D);assert gcd==1 and (full*U)%D==1
 if export is not None:export([x.n for x in extra+control+[separate,nodal]],U%D,D)
 def h(v):return sha256(json.dumps([int(x)for x in v],separators=(',',':')).encode()).hexdigest()[:18]
 print(u,p,'degree',D.degree(),'square numerator',h(separate.n),'nodal numerator',h(nodal.n),'seven-controls-and-both',h(small),'all-21 product unit',h(full),'inverse',h(U%D),flush=True)
 # Independent comparisons occur only after the projective unit calculation and are not its inputs.
 earlier.S=ArchivedScalar
 old=earlier.phase(u,prime)['values']
 for label,q in [('v',v),('a',a),('c4',c4),('c5',c5),('nodal',nodal)]:
  assert q.n==(q.d*reducepoly(old[label]))%D and q.d.gcd(D)==1,(u,p,label)
 # The older square is minus the five-by-five determinant divided by its four-by-four pivot.
 assert (separate.n*prefix.d+separate.d*prefix.n*reducepoly(old['square']))%D==0
 assert (separate.d*prefix.n*prefix.d).gcd(D)==1
 print('  four normalized original clocks and both final residuals match every coefficient of the earlier independent calculation.',flush=True)
 return v,a,c4,c5
if __name__=='__main__':
 for p0 in (1009,1013,1033):
  for u0 in (1,2):phase(u0,p0)
