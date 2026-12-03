"""Direct characteristic-zero reductions of the two original physical cubics, without root selection."""
from pathlib import Path
import argparse,ast,hashlib,json,lzma,re,sys
from math import gcd,lcm
from flint import fmpq_poly as P,fmpz_poly as Z
r=Path(__file__).resolve().parent;src=r.parents[1]/'lean/RKCert/ReviewedNative'
ap=argparse.ArgumentParser();ap.add_argument('--out',type=Path);a=ap.parse_args();out=a.out or src
def show(p):return '['+','.join(str(int(t))for t in p)+']'
def col(name,txt):
 item=re.search(r'^def '+name+r' : Seq\n(.*?)(?:  \| _=>\[\])',txt,re.S|re.M)
 mass={int(i):Z(ast.literal_eval(t)) for i,t in re.findall(r'^  \| (\d+)=>(\[.*?\])$',item[1],re.M)}
 return [mass.get(i,Z()) for i in range(max(mass)+1)]
def point(name,txt):return Z(ast.literal_eval(re.search(r'^def '+name+r' : ZP := (\[.*?\])$',txt,re.M)[1]))
def polyv(q):return P(q[1])/q[0]
def ceilsize(p):return sum(abs(int(i)) for i in p)
def seq(n,p):
 return 'def '+n+' : Seq\n'+''.join(f'  | {i}=>{show(z)}\n' for i,z in enumerate(p)if z)+'  | _=>[]\n'
def pub(x,p):return 'pencil'+('Three' if p==3 else 'Twelve')+str(x)
def file(n,src):
 fp=out/(n+'.lean');s=src
 if a.out:out.mkdir(parents=True,exist_ok=True);fp.write_text(s)
 else:assert fp.read_text()==s,fp
 print(n,len(s.encode()),hashlib.sha256(s.encode()).hexdigest())
raw=lzma.decompress((r.parent/'sdirk-eight-nine-chain-lost-nine-pooled-squares/witness.json.xz').read_bytes())
assert hashlib.sha256(raw).hexdigest()=='285e573b121777db38484c2127f5103b2695d70edb89f4069d1f195241a9107b'
for C in json.loads(raw):
 x=C['x'];d=len(C['G'])-1;tag=str(x)+'D'+str(d);ns='Frame'+tag
 inp=(src/f'SDIRK8ShortPencilData{x}.lean').read_text();rawm=(src/f'SDIRK8ShortFaceData{x}.lean').read_text()
 m,l=col('m'+str(x),rawm),col('pencilL'+str(x),inp);f=point(pub(x,d),inp)
 assert len(m)==len(l)==4 and list(f)==C['G']
 F=P(f);q=lambda t:P(t)%F
 mi,li=list(map(q,m)),list(map(q,l));H=[q(mi[3]*li[i]-li[3]*mi[i])for i in range(3)]
 inv=lambda p:p.xgcd(F)[1]%F
 vi=inv(H[-1]);assert q(vi*H[-1])==1
 h=[q(vi*a)for a in H];U=[q(-li[3]*vi)];V=[q(mi[3]*vi)]
 if d==12:
  shift=q(mi[2]-mi[3]*h[1]);b0=q(mi[0]-shift*h[0]);b1=q(mi[1]-mi[3]*h[0]-shift*h[1])
  bi=inv(b1);assert q(b1*bi)==1
  U=[q((1-shift*U[0])*bi),q(-mi[3]*U[0]*bi)]
  V=[q(-shift*V[0]*bi),q(-mi[3]*V[0]*bi)]
  h=[q(b0*bi),P([1])]
 assert h==list(map(polyv,C['h']))
 lam=lcm(*(int(v.denom())for v in h));nt=lcm(lam,*(int(v.denom())for v in U+V));c=nt//lam
 assert lam>0 and c>0
 def zi(u):assert u.denom()==1;return Z(u.numer())
 H0=[zi(-lam*z)for z in h];U=[zi(-nt*z)for z in U];V=[zi(-nt*z)for z in V]
 # exact integral univariate identity for every coefficient, not merely values modulo f
 rows=[sum((m[i]*U[k-i]for i in range(4)if 0<=k-i<len(U)),Z())+sum((l[i]*V[k-i]for i in range(4)if 0<=k-i<len(V)),Z())-c*(H0[k]if k<len(H0)else Z())for k in range(12)]
 Q=[]
 for z in rows:
  w,rem=divmod(z,f);assert rem==0;Q.append(w)
 assert H0[-1]==Z([-lam])
 def cap(p):return max((ceilsize(t)for t in p),default=0)
 bound=1<<(1+(12*(cap(m)*cap(U)+cap(l)*cap(V))+ceilsize(f)*cap(Q)+c*cap(H0)).bit_length())
 stem='SDIRK8NineFiber'+tag;CUB='SDIRK8NineCubicRestriction'
 header=lambda imports:'module\n\n'+''.join('public import RKCert.ReviewedNative.'+t+'\n'for t in imports)+'import Mathlib.Tactic.NormNum\nimport Mathlib.Tactic.FinCases\nimport Mathlib.Tactic.LinearCombination\nimport Mathlib.Tactic.Ring\n\n@[expose] public section\nnamespace RKResearch.Certified.Graded.DepthNine.ClosedFiber.'+ns+'\nopen DepthEight.LostHead DepthEight.ShortFace OrientedPencil IntegerPolyRootReplay IntegerPolyRootReplay.Packing QuadraticPackedRead\n\n'
 footer='\nend RKResearch.Certified.Graded.DepthNine.ClosedFiber.'+ns+'\n'
 base=header([CUB])+''.join(seq(n,p)+'\n'for n,p in [('u',U),('v',V),('w',Q)])
 base+=f'def numP : ZP := {show(H0[0])}\n'
 if d==3:
  base+=f'def numS : ZP := {show(H0[1])}\ndef law : Law:=⟨{lam},numS,numP,by decide⟩\ndef yr : Form:=atom 0 [] [1]\n'
  tgt='  | 0=>numP\n  | 1=>numS\n  | 2=>[-'+str(lam)+']\n'
 else:
  base+=f'def law : Law:=⟨1,[],[],by decide⟩\ndef yr : Form:=atom {lam-1} numP []\n'
  tgt='  | 0=>numP\n  | 1=>[-'+str(lam)+']\n'
 base+='def target : Seq\n'+tgt+'  | _=>[]\n\n'
 base+=f'''set_option maxRecDepth 4096 in
theorem original_rows (i : Fin 12) :
    equalCheck {bound} (wordRow m{x} u pencilL{x} v i) (rowMod {pub(x,d)} w target {c} i)=true := by
  fin_cases i <;> decide
'''
 file(stem,base+footer)
 sem=header([stem])+'''variable {K : Type*} [Field K] [CharZero K]

'''+f'''theorem actual_section (g y : K) (ng : g≠0) (m : rawM g (g*{x}) (g*y)=0)
    (l : shortL g (g*{x}) (g*y)=0) (factor : eval {pub(x,d)} g=0) :
    ∃z : K,Section {pub(x,d)} law yr g y z := by
  have mp:=mass{x} g y
  rw [m,mul_zero] at mp
  have hm:=(mul_eq_zero.mp mp.symm).resolve_left (pow_ne_zero 6 ng)
  have hl:=(read_det{x} g y).symm.trans (gate_{'one'if x==1 else 'two'} g y ng l)
  have pad : hor10 y (values g pencilL{x})=hor4 y (values g pencilL{x}):=by
    simp [hor10,hor4,values,pencilL{x},IntegerPolyRootReplay.eval]
  have root:=two_cubics_restrict g y m{x} u pencilL{x} v w target {pub(x,d)} {c}
    (by norm_num) factor hm (pad.trans hl) (fun i=>eq_of_packed g (original_rows i))
'''
 if d==3:
  sem+=f'''  refine ⟨y,factor,?_,?_⟩
  · change ({lam}:K)*y^2=eval numS g*y+eval numP g
    simp only [hor12,values,target,eval,Int.cast_neg,Int.cast_ofNat,mul_zero,add_zero] at root
    linear_combination -root
  · simp [yr,atom,val,Packing.read,eval]
'''
 else:
  sem+=f'''  refine ⟨0,factor,by simp [holds,law,eval],?_⟩
  change (eval numP g+0*eval [] g)/({lam}:K)=y
  apply (div_eq_iff (by norm_num)).mpr
  simp only [hor12,values,target,eval,Int.cast_neg,Int.cast_ofNat,mul_zero,add_zero] at root
  simpa only [zero_mul,add_zero] using (show eval numP g=y*({lam}:K) by linear_combination root)
'''
 if d==12 and lam==1:
  sem=sem.split('  change (eval numP g+0*eval [] g)')[0]+'''  simp [yr,val,atom,Packing.read]
  simp [hor12,values,target,eval] at root
  linear_combination root
'''
 file(stem+'Carrier',sem+footer)
