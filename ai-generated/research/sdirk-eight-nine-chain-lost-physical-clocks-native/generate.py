"""Recover all nine physical clock sites in the four original algebras, with prefix-unit checks."""
from pathlib import Path
import argparse,ast,hashlib,json,lzma,math,re,sys
from flint import fmpq_poly as Q
r=Path(__file__).resolve().parent;src=r.parents[1]/'lean/RKCert/ReviewedNative'
sys.path.insert(0,str(r.parent/'sdirk-eight-depth-seven-d7-signed-zero-four-moments-native'))
from four_field_circuit import Scalar,Context,norm,zs
sys.path.insert(0,str(r.parent/'sdirk-eight-depth-nine-delayed-head-rational-certificates'))
from rational import algebras
def rational(v):return Q(v[1])/v[0]
class Chart(Context):
 def __init__(self,data):
  self.data=data;self.mod=Q(data['G']);self.A,ex=algebras(data['G'],[]);h=[self.A(rational(q))for q in data['h']];self.T=ex(h)
  self.x=data['x'];self.d=len(data['G'])-1;self.tag=str(self.x)+'D'+str(self.d)
  lam=math.lcm(*(int(z.v.denom())for z in h));self.law=(lam,(-h[1].v)*lam,(-h[0].v)*lam)if self.d==3 else(1,Q(),Q())
  self.E=lambda a,b=0:self.T(self.A(Q(a)),self.A(Q(b)))
  self.decls={}
 def ext(self,k,v,sem=None,pf=()):
  n=math.lcm(int(v.a.v.denom()),int(v.b.v.denom()));return self.atom(k,n,v.a.v*n,v.b.v*n,sem,pf)
 def cell(self,row):return self.E(rational(row[0]),rational(row[1]))
 def lit(self,n):return f'atom {n.n-1} {zs(n.a)} {zs(n.b)}'
 def table(self,k,v):
  used=[f'  | {i}=>'+self.lit(t) for i,t in enumerate(v[:-1])]+['  | _=>'+self.lit(v[-1])]
  return f'def {k} (i : Fin {len(v)}) : Form:=\n  match i.val with\n'+'\n'.join(used)+'\n'
 def product(self,x):
  v=self.integer(1)
  for t in reversed(x):v=t*v
  return v
 def horizon(self,x,P):
  v=self.atom('unused',1,P[3],0)
  for j in [2,1,0]:v=self.atom('unused',1,P[j],0)+x*v
  return v
 def cubs(self):
  txt=(src/f'SDIRK8ShortFaceData{self.x}.lean').read_text();w=re.search(r'def p'+str(self.x)+r'S : Chart\n(.*?)\| _,_=>\[\]',txt,re.S)[1]
  box={(int(i),int(j)):Q(ast.literal_eval(a))for i,j,a in re.findall(r'^  \| (\d+),(\d+)=>(\[.*?\])$',w,re.M)}
  return [[box.get((i,j),Q())for j in range(4)]for i in range(2)]
 def prefix(self,case):
  return 'module\n\n'+''.join('public import RKCert.ReviewedNative.'+x+'\n'for x in case)+'import Mathlib.Tactic.FinCases\nimport Mathlib.Tactic.NormNum\n\n@[expose] public section\nnamespace RKResearch.Certified.Graded.DepthNine.ClosedFiber.Frame'+self.tag+'\nopen ThreeClocks DepthEight.LostHead DepthEight.ShortFace OrientedPencil IntegerPolyRootReplay QuadraticPackedRead\n\n'
 def tail(self):return '\nend RKResearch.Certified.Graded.DepthNine.ClosedFiber.Frame'+self.tag+'\n'
 def checks(self,name,lhs,rhs,pairs,idx=''):
  s=[self.bounds(a,b)for a,b in pairs];bits=max(k for k,_ in s);slots=max(k for _,k in s)
  f='pencil'+('Three' if self.d==3 else 'Twelve')+str(self.x)
  return (f'set_option exponentiation.threshold {max(256,1<<(bits-1).bit_length())} in\nset_option maxRecDepth 16384 in\nset_option maxHeartbeats 4000000 in\ntheorem {name} {idx}: check {f} {bits} {slots} {lhs} {rhs}=true := by\n  '+('fin_cases i <;> decide'if idx else'decide')+'\n'),(bits,slots)
def emit(data,out,force):
 C=Chart(data);x=C.x;d=C.d;tag=C.tag;f='pencil'+('Three'if d==3 else'Twelve')+str(x)
 n='SDIRK8NineClock'+tag;carrier='SDIRK8NineFiber'+tag+'Carrier'
 site=[C.cell(v)for v in data['clock']];site=site[:4]+site[5:];cs=[C.ext(f'(sites {j})',v)for j,v in enumerate(site)]
 G=C.atom('(castP [0,1])',1,[0,1],0);I=C.integer(1);yv=C.E(0,1);yr=C.ext('yr',yv)
 if d==3:assert yr.n==1 and yr.b==1
 else:assert not yr.b
 m=cs[4];U=G*yr;r=[G,*[G.scale(1+j*x)for j in (1,2,3)],m,m.scale(2)-G.scale(3-x),(I-G)-U.scale(2),(I-G)-U,I-G]
 assert [v.value()for v in r]==site
 ds=[C.horizon(yr,pol)for pol in C.cubs()]
 A,BA=C.checks('middle_row',f'(prod law (sites 4) (fourRead law yr (p{x}S 0)))',f'(fourRead law yr (p{x}S 1))',[(m*ds[0],ds[1])])
 S,BS=C.checks('site_rows',f'(clockForm law {x} yr (sites 4) i)','(sites i)',list(zip(r,cs)),'(i : Fin 9) ')
 gaps=[C.product([cs[i]-cs[j]for j in range(i)]) for i in range(9)]
 inv=[C.ext(f'(prefixInv {i})',v.value().inv())for i,v in enumerate(gaps)]
 V,BV=C.checks('gap_rows','(prod law (prefixInv i) (gaps law sites i))','(castP [1])',[(iv*g,I)for iv,g in zip(inv,gaps)],'(i : Fin 9) ')
 def write(n,s):
  fp=out/(n+'.lean');s=s.strip()+'\n'
  if force:out.mkdir(parents=True,exist_ok=True);fp.write_text(s)
  else:assert s==fp.read_text(),fp
  return len(s.encode())
 dataN=n+'Data';clockN=n+'Rows';cutN=n+'Gaps';actualN=n+'Physical'
 sizes=[write(dataN,C.prefix([carrier,'SDIRK8NinePackedClockRead'])+C.table('sites',cs)+'\n'+C.table('prefixInv',inv)+C.tail()),
  write(clockN,C.prefix([dataN])+A+'\n'+S+C.tail()),write(cutN,C.prefix([dataN])+V+C.tail())]
 s=C.prefix([clockN,cutN])+'''variable {K : Type*} [Field K] [CharZero K]

'''+f'''theorem clock_model {{c : Fin 10→K}} {{g y z : K}} (p : Section {f} law yr g y z)
    (shape : LostTen c g (g*{x}) (g*y)) (rep : c 4=(3-({x}:K))*g) :
    c ∘ (4:Fin 10).succAbove=fun i=>val (sites i) g z := by
  have den:=pair{x}S_0 g y
  have num:=pair{x}S_1 g y
  change 161280*stamp1 g (g*{x}) (g*y)=g^6*input p{x}S g y 1 at num
  have paid:=reflect_eq _ _ _ g z p.base middle_row
  rw [prod_val _ _ _ _ _ p.quadratic,fourRead_val _ _ _ _ _ p.quadratic,
    fourRead_val _ _ _ _ _ p.quadratic,p.opposite] at paid
  have mid:=original_middle shape.middle shape.live (by norm_num : (161280:K)≠0) den num paid
  have shift : (({x}:ℤ):K)=({x}:K):=by norm_num
  have step:=clockForm_original (L:=law) (x:=({x}:ℤ)) (Y:=yr) (M:=sites 4) (c:=c) (g:=g) (y:=y) (z:=z)
    (by rw [shift];exact shape) (by rw [shift];exact rep) p.quadratic p.opposite mid
  exact step.trans (funext (fun i=>reflect_eq _ _ _ g z p.base (site_rows i)))

theorem all_distinct {{g y z : K}} (p : Section {f} law yr g y z) :
    Function.Injective (fun i=>val (sites i) g z) := by
  apply separated law sites g z p.quadratic
  intro i vanished
  have eq:=reflect_eq _ _ _ g z p.base (gap_rows i)
  rw [prod_val _ _ _ _ _ p.quadratic,vanished,mul_zero,castP_val] at eq
  simp [eval] at eq
'''
 sizes.append(write(actualN,s+C.tail()))
 print('shift',x,'degree',d,'bytes',sizes,'middle/9 coordinates/9 unit Vandermonde prefixes (bits,slots)', BA,BS,BV)
def inputs():
 raw=lzma.decompress((r.parent/'sdirk-eight-nine-chain-lost-nine-pooled-squares/witness.json.xz').read_bytes())
 assert hashlib.sha256(raw).hexdigest()=='285e573b121777db38484c2127f5103b2695d70edb89f4069d1f195241a9107b'
 return json.loads(raw)
if __name__=='__main__':
 ap=argparse.ArgumentParser();ap.add_argument('--out',type=Path);a=ap.parse_args()
 for v in inputs():emit(v,a.out or src,a.out is not None)
