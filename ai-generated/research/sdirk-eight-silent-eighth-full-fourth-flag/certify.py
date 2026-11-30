"""No shared Gaussian pole and no repeated clock in the exact original quotient-profile tower."""
import sys,importlib.util,itertools,os,json
from hashlib import sha256
from pathlib import Path
from flint import fmpz_poly,nmod_poly
ROOT=Path(__file__).resolve().parent;RESEARCH=ROOT.parent
def load(n,f):
 sp=importlib.util.spec_from_file_location(n,f);a=importlib.util.module_from_spec(sp);sp.loader.exec_module(a);return a
h=load('grouped_kernel',RESEARCH/'sdirk-eight-repeated-silent-eighth-eight-distinct-ordinary/source.py')
zero=load('zero_adj_finite',RESEARCH/'sdirk-eight-quadratic-quintic-zero-adjacent-weight-independent-eighth/source.py')
NAME='SDIRK8FullFourthFlagAtSilentEighth'
def inputs(fr):
 v,u,g,X=h.C.gens();A,B,m,ha,hb=h.head(v,fr);a,b,c,x,r=h.gp(A,B,g,u);ia,ib=4*v-2,(-4*v-2 if fr=='star' else 4*(3-2*v)/7);Q=h.rd((b-X)*h.l4(a)*ia+(X-a)*h.l4(b)*ib)
 coef=lambda i:h.C.from_dict({(v,u,g,0):q for (v,u,g,n),q in Q.to_dict().items() if n==i});q0,q1=coef(0),coef(1)
 P=h.rd(q0**4+2*q0**3*q1+h.Q(9,7)*q0*q0*q1*q1+h.Q(2,7)*q0*q1**3+h.Q(1,70)*q1**4);G=h.source(fr)[1]
 a0,b0=h.rd(h.l4(a)*hb-h.l4(b)*ha),h.rd(2*h.l4(c)-(1+2*u-u*u)*h.l4(x))
 assert [j.degrees()[2] for j in (G,P,a0,b0)]==[9,20,4,4]
 return G,P,a0,b0
def witness(K,Z,fr,p,vt,vu,weight,vs,Q,L,y,rho,mm,unit):
 g,A,B,m,ha,hb,s,hs,x,c,r=vs;pe=[A,B,s,y,c/g,x/g];w=unit*(mm[1]**2-4*mm[0]*mm[2])*mm[2]
 for i,j in itertools.combinations(pe,2):w*=i-j
 for e in pe:w*=mm(e)
 assert not w.is_zero();return int(w.norm()),2*weight
def crt(f,values):
 p=f.modulus();x=nmod_poly([0,1],p);M=x**0;C=x*0
 for v,a in values:
  d,b,_=M.xgcd(v);assert d==1 and a%p;C+=M*((b*(nmod_poly([a],p)-C))%v);M*=v
 assert M==f;return f.derivative()*C%f
def vec(A,B):
 p=A.modulus();g,u,v=A.xgcd(B);assert g==1 and A*u+B*v==1;cs=[[int(c) for c in q.coeffs()] for q in (A,B,u,v)];f,h0,u,v=map(fmpz_poly,cs);D=f*u+h0*v-1;assert all(k>=0 and k%p==0 for k in D.coeffs());cs.append([int(k//p) for k in D.coeffs()]);return cs
def emit(path,txt):
 if os.environ.get('RK8_EMIT')=='1':path.write_text(txt)
 else:assert path.read_text()==txt
def main():
 rec={}
 for fr in ('star','arithmetic'):
  ins=inputs(fr)
  for p,v,u in ((1031,279,316),(1129,203,238)):
   g,j,a,b=[h.mod(q,p,v,u) for q in ins];assert [q.degree() for q in (g,j,a,b)]==[9,20,4,4];f,cs=zero.allbase(fr,p,v,u,witness);assert f==g/g.leading_coefficient()
   print(fr,p,'full shared-root, constant and entire ordinary-distinct resultant receipts',g.degree(),j.degree(),a.degree(),b.degree(),[(v.degree(),d) for v,d in cs],flush=True)
   for n,(y,z) in {'NoCommonGaussian':(g,j),'NotConstant':(a,b),'NoOrdinaryDuplicate':(f,crt(f,cs))}.items():rec[fr+n+str(p)]=(p,vec(y,z))
 emit(ROOT/'receipts.json',json.dumps(rec,sort_keys=True,indent=1)+'\n')
 s='''module

public import Init

/-! Source-bound finite certificates for full nonfirst fourth-flag rank at an actual silent eighth. -/
@[expose] public section
namespace RKCert.Portable.'''+NAME+'''
set_option maxRecDepth 50000
def pack (a : List Nat) : Nat := a.foldr (fun x y => x + (2^32)*y) 0
def gate (p : Nat) (f h u v a : List Nat) : Bool :=
  decide (f.length ≤ 21 ∧ h.length ≤ 21 ∧ u.length ≤ 21 ∧ v.length ≤ 21 ∧ a.length ≤ 42) &&
  [f,h,u,v].all (fun z => z.all (fun n => decide (n<p))) &&
  a.all (fun n => decide (1+p*n < 2^32)) && decide (42*(p-1)^2 < 2^32) &&
  pack f * pack u + pack h * pack v == 1 + p * pack a
'''
 for k,(p,a) in sorted(rec.items()):
  for n,q in zip('fhuva',a):s+='def '+k+n+' : List Nat := '+str(q)+'\n'
  s+='theorem '+k+' : gate '+str(p)+' '+' '.join(k+n for n in 'fhuva')+' = true := by decide\n';print('packed',k,sha256(repr(a).encode()).hexdigest())
 s+='end RKCert.Portable.'+NAME+'\nend\n';emit(ROOT.parents[1]/'lean/RKCert/ReviewedNative'/(NAME+'.lean'),s)
if __name__=='__main__':main()
