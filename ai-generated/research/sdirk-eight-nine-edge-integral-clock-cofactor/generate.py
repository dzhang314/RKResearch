"""Generate only the four missing word cells. The eleven public cells are reused."""
from pathlib import Path
from functools import cache
import argparse
import sympy as s
ap=argparse.ArgumentParser();ap.add_argument('--emit',type=Path);ap.add_argument('--check',type=Path);a=ap.parse_args()
g,x,y,U,V=s.symbols('g x y U V'); prefix='SDIRK8RegularWordCell';ns='RKResearch.Certified.Graded.DepthEight.MarkedCell';forms={}
def pack(n,im,body,tac=()):
 forms[n]='module\n\n'+''.join('public import RKCert.ReviewedNative.'+m+'\n'for m in im)+''.join('import Mathlib.Tactic.'+m+'\n'for m in tac)+'\n@[expose] public section\nnamespace '+ns+'\n'+body.strip()+'\n\nend '+ns+'\n'
@cache
def wval(w,n):
 if not w:return s.Rational(1,n)
 t=w[1:];c=w[0];next=wval(t,n+1);zero=wval(t,n)
 return s.expand(next/n-g*zero if c=='N' else next-{'U':U,'V':V,'C':0}[c]*zero)
def lean(z):return str(z).replace('**','^').replace(' ','').replace('U','u').replace('V','v')
def letters(w,actual=False):
 m={'N':'.hop g','C':'.mark 0','U':'.mark '+('(g+g*x)'if actual else 'u'),'V':'.mark '+('(1-g-g*y)'if actual else 'v')}
 return '['+','.join(m[t]for t in w)+']'
def grid(f):
 p=s.Poly(f,y,x);assert p.degree(y)<=3 and p.degree(x)<=3
 rows=[]
 for j in range(4):
  for i in range(4):
   u=list(reversed(s.Poly(p.coeff_monomial(y**j*x**i),g).all_coeffs()));assert len(u)<=8 and all(c.is_Integer for c in u)
   rows.append('  | %s,%s=>[%s]'%(j,i,','.join(map(str,u))))
 return '\n'.join([*rows,'  | _,_=>[]'])
for w in ('','C','CC','CCC'):
 n=w or 'Empty';q=[];wr=[];f=[];defs=[]
 for name,aa,bb in [('MM','NU','VN'),('HM','NN','VN'),('MH','NU','NN'),('HH','NN','NN')]:
  t=aa+w+bb;F=s.expand(40320*wval(t,1));assert all(z.is_Integer for z in s.Poly(F,g,U,V).coeffs())
  z='v'+n+name;q.append(z);wr.append(t);f.append(F.subs({U:g+g*x,V:1-g-g*y}));v=' '.join(['g']+(['u']if 'U'in t else[])+(['v']if 'V'in t else[]))
  defs.append(f'''def {z} ({v} : K) : K:={lean(F)}
set_option maxHeartbeats 1600000 in
theorem r{n}{name} [CharZero K] ({v} : K) : 40320*model {letters(t)} 1={z} {v} := by
  norm_num [model,{z}]
  ring''')
 aa,bb,cc,dd=f
 S=lambda t:g*g*(3*t-2*g)
 E=lambda t:4*t*g*g-(g*g+2*g*t-t*t)*(2*g-t)
 f=s.cancel((-S(g*y)*(S(g*x)*aa-E(g*x)*bb)-E(g*y)*(S(g*x)*cc-E(g*x)*dd))/g**6)
 pack(prefix+n+'Data',['GradedMarkedCellModel'],'def data'+n+' : Cell\n'+grid(f))
 pack(prefix+n+'Words',['GradedShiftedWordMoments'],'open ShiftedWords\nvariable {K : Type*} [Field K]\n\n'+'\n\n'.join(defs),['NormNum','Ring'])
 z='\n    '.join('(40320*model '+letters(t,True)+' 1)' for t in wr)
 pack(prefix+n,[prefix+n+'Words',prefix+n+'Data'],f'''open ShiftedWords Accelerated CubicReads
variable {{K : Type*}} [Field K] [CharZero K]

set_option maxHeartbeats 2400000 in
theorem cell{n} (g x y : K) : 40320*trace g (g*x) (g*y) {letters(w)}=g^6*value data{n} g x y := by
  rw [scaled]
  change fourReads _ _ _ _ {z}=_
  rw [{','.join('r'+n+s for s in ['MM','HM','MH','HH'])}]
  simp only [fourReads,slope,feedCoefficient,{','.join(q)},value,panel,data{n},IntegerPolyRootReplay.eval]
  push_cast
  ring''',['Ring'])
for n,z in forms.items():
 if a.emit:(a.emit/(n+'.lean')).write_text(z)
 if a.check:assert (a.check/(n+'.lean')).read_text()==z
print('Four previously absent literal cells: empty, C, CC, CCC. Sixteen word models and four bicubics; twelve generated proof sources.')
