from pathlib import Path
from group_bezout import groups,records
S=Path(__file__).resolve().parents[2]/'lean/RKCert/ReviewedNative'
def write(n,imps,body):
 p=S/(n+'.lean');p.write_text('module\n\n'+''.join('public import RKCert.ReviewedNative.'+k+'\n' for k in imps)+'\n@[expose] public section\nnamespace RKResearch.Certified.Graded.IntegralWord.PackedCuts\nopen IntegerPolyRootReplay IntegerPolyRootReplay.Packing RKCert.Portable.SDIRK8DepthSevenRealDiagonals\n\n'+body.strip()+'\n\nend RKResearch.Certified.Graded.IntegralWord.PackedCuts\n')
def expr(ls):
 return '.atom [1]' if not ls else '(.times (.atom d'+str(ls[0])+') '+expr(ls[1:])+')' if len(ls)>1 else '(.atom d'+str(ls[0])+')'
names='ABCD'
intro='\n'.join('def group'+n+' : Expr := '+expr(list(g)) for n,g in zip(names,groups))
write('SDIRK8ResidualFactorGroups',['SDIRK8CutFactorGuard'],intro+'''

theorem incompatible_of_bezout {K : Type*} [Field K] [CharZero K] (g : K) (p q : Expr)
    (h k : ZP) (u : ℤ) (nonzero : u≠0) (base : ℕ)
    (checked : equalCheck base (.plus (.times (.atom h) p) (.times (.atom k) q)) (.atom [u])=true) :
    ¬(Packing.read g p=0 ∧ Packing.read g q=0) := by
  rintro ⟨p0,q0⟩
  have eq:=eq_of_packed g checked
  change eval h g*Packing.read g p+eval k g*Packing.read g q=(u:K)+g*0 at eq
  rw [p0,q0,mul_zero,mul_zero,zero_add,mul_zero,add_zero] at eq
  exact (Int.cast_ne_zero.mpr nonzero) eq.symm
''')
for i,j,d,h,k,b in records():
 a,c=names[i],names[j];name=a+c;r=2**b;arr=lambda l:'['+','.join(map(str,l))+']'
 # fully literal positive integer; avoids arbitrary-width exponent elaboration
 body='def gcofactor'+name+'L : ZP := '+arr(h)+'\n\ndef gcofactor'+name+'R : ZP := '+arr(k)+'\n\n'
 body+='set_option maxRecDepth 8192 in\nset_option maxHeartbeats 1200000 in\n'
 body+='theorem incompatible'+name+' {K : Type*} [Field K] [CharZero K] (g : K) :\n    ¬(Packing.read g group'+a+'=0 ∧ Packing.read g group'+c+'=0) :=\n  incompatible_of_bezout g group'+a+' group'+c+' gcofactor'+name+'L gcofactor'+name+'R\n    '+str(d)+' (by decide) '+str(r)+' (by decide)'
 write('SDIRK8ResidualFactor'+name,['SDIRK8ResidualFactorGroups'],body)
