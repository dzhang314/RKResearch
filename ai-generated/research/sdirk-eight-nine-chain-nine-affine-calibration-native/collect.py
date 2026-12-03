"""Bind every immutable finite arithmetic page to one original algebra point."""
from pathlib import Path
import argparse,importlib.util
r=Path(__file__).resolve().parent;src=r.parents[1]/'lean/RKCert/ReviewedNative'
sp=importlib.util.spec_from_file_location('native_affine_data',r/'generate.py');fit=importlib.util.module_from_spec(sp);sp.loader.exec_module(fit)
def emit(data,out,force):
 C=fit.clock.Chart(data);x=C.x;tag=C.tag;rep=2-x;early=[j for j in range(4)if j!=rep]
 f='pencil'+('Three'if C.d==3 else'Twelve')+str(x);pre='SDIRK8NineFit'+tag
 def save(name,parents,body):
  a=(C.prefix(parents)+'open MarkedQuadrature MarkedQuadrature.NineFit OriginalMarkFit\n'+
   'variable {K : Type*} [Field K] [CharZero K] {g y z : K}\n\n'+body+C.tail()).strip()+'\n'
  p=out/(pre+name+'.lean')
  if force:p.write_text(a)
  else:assert p.read_text()==a,p
 p=f'(p : Section {f} law yr g y z)'
 powidx=f'''private theorem power_transition {p} (k : Fin 8) (i : Fin 9) :
    val (cpow (k.val+1) i) g z=val (cpow k.val i) g z*val (sites i) g z := by
  fin_cases k
'''
 for k in range(8):powidx+=f'  · exact (reflect_eq _ _ _ g z p.base (power_step_{k} i)).symm.trans (prod_val _ _ _ _ _ p.quadratic)\n'
 powidx+=f'''
theorem actual_powers {p} (k : ℕ) (hk : k≤8) (i : Fin 9) :
    val (cpow k i) g z=val (sites i) g z^k :=
  powers_of_steps (n:=8) (fun j l=>val (cpow j l) g z) (fun l=>val (sites l) g z)
    (fun _=>by simp [cpow,castP_val,eval]) (power_transition p) k hk i
'''
 save('PowerRead',[pre+'Step'+str(i)for i in range(8)]+['QuadraticPackedMomentPowers','SDIRK8NinePhysicalSquareReads'],powidx)
 moments=''
 for t,leg in enumerate(['wZero','wSlope','hZero','hSlope']):
  top=8 if t<2 else 5
  rw='(1:K)/((k+1:ℕ):K)'if t==0 else('if k=8 then 1 else 0'if t==1 else'0')
  moments+=f'''theorem actual_{leg} {p} (k : ℕ) (hk : k≤{top}) :
    moment (fun i=>val ({leg} i) g z) (fun i=>val (sites i) g z) k={rw} := by
  have row (j : Fin {top+1}) : val (massSum 9 (fun i=>prod law ({leg} i) (cpow j.val i))) g z=
    {rw.replace('k','j.val')} := by
'''
  if t>0:moments+='    have zero : val (castP [0]) g z=0:=by simp [castP_val,eval]\n'
  if t==1:moments+='    have one : val (castP [1]) g z=1:=by simp [castP_val,eval]\n'
  moments+='    fin_cases j\n'
  for k in range(top+1):
   rhs=f'(integral_val {k} g z)' if t==0 else('one' if t==1 and k==8 else'zero')
   moments+=f'    · exact (reflect_eq _ _ _ g z p.base {leg}_moment_{k}).trans {rhs}\n'
  moments+=f'''  exact (fixed_moment_val law sites {leg} (cpow k) k g z p.quadratic (actual_powers p k (by omega))).symm.trans
    (row ⟨k,by omega⟩)

'''
 save('MomentRead',[pre+'PowerRead']+[pre+'Moment'+str(i)for i in range(9)],moments)
 a=f'''theorem original_calibration {p} :
    Calibration {rep} (fun i=>val (sites i) g z) (earlyFactor g (g*{x}))
      (fun i=>val (wZero i) g z) (fun i=>val (wSlope i) g z)
      (fun i=>val (hZero i) g z) (fun i=>val (hSlope i) g z) := by
  have remaining : ∀i : Fin 9,i≠({rep}:Fin 9)→i∉late→i={early[0]} ∨ i={early[1]} ∨ i={early[2]}:=by decide
  have shift : (({x}:ℤ):K)=({x}:K):=by norm_num
  have opening (i : Fin 9) : val (openForm law {x} i) g z=earlyFactor g (g*{x}) i:=by
    change val _ _ _=Graded.DelayedRatio.Factor g (g*{x}) i.val
    simpa only [shift] using openForm_val law {x} i g z p.quadratic
  have transfer (w h : Form) (i : Fin 9) (checked : val (prod law (openForm law {x} i) w) g z=val h g z) :
      val h g z=earlyFactor g (g*{x}) i*val w g z:=by
    rw [←checked,prod_val _ _ _ _ _ p.quadratic,opening]
  refine ⟨actual_wZero p,actual_wSlope p,actual_hZero p,actual_hSlope p,?_,?_⟩
'''
 for nm in ['hZero','hSlope']:
  a+='  · intro i ne outside\n    rcases remaining i ne outside with rfl|rfl|rfl\n'
  for j in early:a+=f'    · exact transfer _ _ _ (reflect_eq _ _ _ g z p.base {nm}_known_{j})\n'
 save('Calibrated',[pre+'MomentRead',pre+'Early'],a)
 print('phase',x,'base',C.d,'all stored successor powers through eight, 30 literal affine mass/mark moments and 3x2 complete opening reads bound to every specialization.')
if __name__=='__main__':
 ap=argparse.ArgumentParser();ap.add_argument('--out',type=Path);a=ap.parse_args()
 for data in fit.clock.inputs():emit(data,a.out or src,a.out is not None)
