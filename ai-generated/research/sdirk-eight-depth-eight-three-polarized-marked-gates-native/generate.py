"""Regenerate integral bicubics from scalar shifted rooted words, rather than fitting any tableau."""
import argparse
from functools import cache
from pathlib import Path
import sympy as s
ap=argparse.ArgumentParser()
ap.add_argument('--emit',type=Path)
ap.add_argument('--check',type=Path)
args=ap.parse_args()
g,x,y,U,V=s.symbols('g x y U V')
pre='SDIRK8MarkedCell'
ns='RKResearch.Certified.Graded.DepthEight.MarkedCell'
out={}
words=['N','NN','NNN','CN','NC','CNN','NCN','NNC','CCN','CNC','NCC']
sides=['MM','HM','MH','HH']
def wrap(n,im,body,tac=()):
 out[n]='module\n\n'+''.join('public import RKCert.ReviewedNative.'+m+'\n'for m in im)+''.join('import Mathlib.Tactic.'+m+'\n'for m in tac)+'\n@[expose] public section\nnamespace '+ns+'\n'+body.strip()+'\n\nend '+ns+'\n'
def lean(e):return str(s.expand(e)).replace('**','^').replace(' ','')
@cache
def model(w,n):
 if not w:return s.Rational(1,n)
 a,p=w[0],w[1:]
 if a=='N':return s.expand(model(p,n+1)/n-g*model(p,n))
 return s.expand(model(p,n+1)-{'X':U,'Y':V,'C':0}[a]*model(p,n))
def lword(w,actual=False):
 d={'N':'.hop g','C':'.mark 0','X':'.mark '+('(g+g*x)'if actual else'u'),'Y':'.mark '+('(1-g-g*y)'if actual else'v')}
 return '['+','.join(d[c]for c in w)+']'
def table(f):
 rr=s.Poly(f,y,x);assert rr.degree(y)<=3 and rr.degree(x)<=3
 a=[]
 for j in range(4):
  for i in range(4):
   q=s.Poly(rr.coeff_monomial(y**j*x**i),g);v=list(reversed(q.all_coeffs()));assert all(t.is_Integer for t in v) and len(v)<=8
   a.append('  | %d,%d=>[%s]'%(j,i,','.join(map(str,v))))
 a.append('  | _,_=>[]')
 return '\n'.join(a)
sl=lambda t:g*g*(3*t-2*g)
ee=lambda t:4*t*g*g-(g*g+2*g*t-t*t)*(2*g-t)
for w in words:
 vals=[];forms=[];parts=[];terms=[]
 for side in sides:
  h=('NX'if side[0]=='M'else'NN')+w+('YN'if side[1]=='M'else'NN')
  f=s.expand(40320*model(h,1));assert all(v.is_Integer for v in s.Poly(f,g,U,V).coeffs())
  vals.append(f.subs({U:g+g*x,V:1-g-g*y}));forms.append(h)
  vs=' '.join(['g']+(['u']if 'X'in h else[])+(['v']if 'Y'in h else[]))
  nn='v'+w+side;fn='r'+w+side;terms.append(nn)
  parts.append(f'''def {nn} ({vs} : K) : K := {lean(f).replace('U','u').replace('V','v')}

set_option maxHeartbeats 1600000 in
theorem {fn} [CharZero K] ({vs} : K) : 40320*model {lword(h)} 1={nn} {vs} := by
  norm_num [model,{nn}]
  ring''')
 a,b,c,d=vals
 F=s.cancel((-sl(g*y)*(sl(g*x)*a-ee(g*x)*b)-ee(g*y)*(sl(g*x)*c-ee(g*x)*d))/g**6)
 assert s.Poly(F,g,x,y).total_degree()<=13
 tb='data'+w;defn='def '+tb+' : Cell\n'+table(F)
 wrap(pre+w+'Data',['GradedMarkedCellModel'],defn)
 if w in ('NN','NNN'):
  if w=='NN':
   parent='SDIRK8CentralTwoRealization';prior='CentralPower.two_model';expand=['CentralPower.gramTwo','CentralPower.mrow0','CentralPower.mrow1','CentralPower.mrow2']
  else:
   parent='SDIRK8MiddleCubicRealization';prior='QuadraticKernel.scalar_model';expand=['QuadraticKernel.rawCubic','QuadraticKernel.signal','QuadraticKernel.row0','QuadraticKernel.row1','QuadraticKernel.row2']
  proof=f'''  rw [show {lword(w)}={'(CentralPower.strictN g 2)'if w=='NN'else'QuadraticKernel.strictThree g'} from rfl,{prior}]
  congr 1
  simp only [{','.join(expand+['QuadraticKernel.profile','ThreeCoordinateKernel.dot','value','panel',tb,'IntegerPolyRootReplay.eval'])}]
  push_cast
  ring'''
  wrap(pre+w,['SDIRK8CentralTwoRealization',parent,pre+w+'Data']if w!='NN'else[parent,pre+w+'Data'],f'''open ShiftedWords Accelerated
variable {{K : Type*}} [Field K] [CharZero K]

set_option maxHeartbeats 1800000 in
theorem cell{w} (g x y : K) : 40320*trace g (g*x) (g*y) {lword(w)}=g^6*value {tb} g x y := by
{proof}''',['Ring'])
  continue
 wrap(pre+w+'Words',['GradedShiftedWordMoments'],'open ShiftedWords\nvariable {K : Type*} [Field K]\n\n'+'\n\n'.join(parts),['NormNum','Ring'])
 form='fourReads _ _ _ _ '+'\n    '.join('(40320*model '+lword(h,True)+' 1)'for h in forms)
 proof=f'''  rw [scaled]
  change {form}=_
  rw [{','.join('r'+w+c for c in sides)}]
  simp only [{','.join(['fourReads','slope','feedCoefficient']+terms+['value','panel',tb,'IntegerPolyRootReplay.eval'])}]
  push_cast
  ring'''
 wrap(pre+w,[pre+w+'Words',pre+w+'Data'],f'''open ShiftedWords Accelerated CubicReads
variable {{K : Type*}} [Field K] [CharZero K]

set_option maxHeartbeats 2400000 in
theorem cell{w} (g x y : K) : 40320*trace g (g*x) (g*y) {lword(w)}=g^6*value {tb} g x y := by
{proof}''',['Ring'])
if args.emit:args.emit.mkdir(parents=True,exist_ok=True)
for n,t in out.items():
 if args.emit:(args.emit/(n+'.lean')).write_text(t)
 if args.check:assert (args.check/(n+'.lean')).read_bytes()==t.encode(),n
print('11 normalized bidegree-(3,3) cells from four original shifted-word models; every coefficient integral and diagonal degree at most seven')
print(f'{len(out)} generated Lean sources; two previously certified pure-hop bodies reused')
