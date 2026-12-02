from pathlib import Path
from itertools import combinations
from size_packed import coefPlane,archive
S=Path(__file__).resolve().parents[2]/'lean/RKCert/ReviewedNative'
T=list(combinations(range(1,7),4))
fmt=lambda t:''.join(map(str,t))
arr=lambda p:'['+','.join(map(str,p))+']'
tr=lambda x:'⟨'+','.join(x)+'⟩'
sh={}
for t in T:
 for a in coefPlane(t):
  for p in a:sh.setdefault(p,'u'+str(len(sh)))
def leafset(t):
 p=coefPlane(t)
 def bi(q):return tr(map(sh.__getitem__,q))
 def tri(q):return tr((bi(q[:4]),bi(q[4:])))
 return tr([bi(q) for q in p[:3]]+[tri(q) for q in p[3:]])
def write(n,imports,lines):
 libs='RKResearch.Certified.IntegerPolyRootReplay'+(' RKResearch.Certified.IntegerPolyRootReplay.Packing' if not n.startswith(('SDIRK8CutTensorData','SDIRK8CutTensorMaterial')) else '')
 s='module\n\n'+'\n'.join('public import RKCert.ReviewedNative.'+k for k in imports)+'\n\n@[expose] public section\nnamespace RKResearch.Certified.Graded.IntegralWord.PackedCuts\nopen '+libs+'\n\n'+'\n'.join(lines)+'\n\nend RKResearch.Certified.Graded.IntegralWord.PackedCuts\n'
 (S/(n+'.lean')).write_text(s)
write('SDIRK8CutTensorData',['GradedIntegralCutCoordinates'],[
 '/-! The 76 different integer coefficient lists in all 420 tensor slots.','Their interpretations are verified from the original marked recurrence, not assumed. -/','',
 *['def '+n+' : ZP := '+arr(p) for p,n in sh.items()],'',
 *['def s'+fmt(t)+' : Sheet ZP := '+leafset(t) for t in T]])
for grp,lbl in enumerate('ABC'):
 basecases=[]
 for t in T[grp*5:(grp+1)*5]:
  basecases+=['set_option maxRecDepth 8192 in','theorem material'+fmt(t)+' : leaves '+' '.join(map(str,t))+'=s'+fmt(t)+' := by rfl','']
 write('SDIRK8CutTensorMaterial'+lbl,['SDIRK8CutTensorData'],basecases[:-1])
head=['open RKCert.Portable.SDIRK8DepthSevenRealDiagonals','',
 'def fg : ZP := [0,1]','def fL : ZP := '+arr(archive['factors']['L']),'',
 'def radix : ℕ := '+str(2**704),'',
 'def powE (u : Expr) : ℕ→Expr','  | 0 => .atom [1]','  | j+1 => .times u (powE u j)','',
 'def productE : List (ZP×ℕ)→Expr','  | [] => .atom [1]','  | (p,j)::rs => .times (powE (.atom p) j) (productE rs)','',
 'def gate (unit : ℤ) (factors : List (ZP×ℕ)) := Expr.coeff unit (productE factors)','',
 'def retained : List ZP := [d5,d7,d9,d17,d24,d28,d33,d39,d42,d81]','']
code=[]
for t in T:
 k=fmt(t);u=archive['rawResultantIntegerUnit'][k];spec=archive['rawResultantFactorization'][k]
 ident=lambda s:{'L':'fL','g':'fg'}.get(s,s)
 code+=['def f'+k+' : List (ZP×ℕ) := ['+','.join('('+ident(p)+','+str(n)+')' for p,n in spec.items())+']',
        'def e'+k+' := gate '+str(u)+' f'+k,'']
write('SDIRK8CutTargetFactors',['IntegerPackedExprEquality','SDIRK8DepthSevenRealDiagonals'],head+code[:-1])
for t in T:
 k=fmt(t);lis=['set_option maxRecDepth 8192 in','set_option maxHeartbeats 2000000 in',
   'theorem packed'+k+' : equalCheck radix (Circuit.encoded s'+k+') e'+k+'=true := by decide','',
   'theorem factored'+k+' {R : Type*} [CommRing R] (g : R) :','    projection g '+' '.join(map(str,t))+'=read g e'+k+' := by',
   '  rw [← Circuit.encoded_spec,material'+k+']','  exact eq_of_packed g packed'+k]
 write('SDIRK8CutPacked'+k,['GradedIntegralCutCircuit','SDIRK8CutTensorMaterial'+'ABC'[T.index(t)//5],'SDIRK8CutTargetFactors'],lis)
