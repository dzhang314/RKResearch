"""Generate checked original-polynomial integer identities, without any tableau assumptions."""
import certify as v
from pathlib import Path
from flint import fmpz_poly as Z
import argparse,tempfile
ap=argparse.ArgumentParser();ap.add_argument('--source-root',type=Path,default=Path(__file__).resolve().parents[2]/'lean/RKCert/ReviewedNative')
args=ap.parse_args();work=tempfile.TemporaryDirectory();S=Path(work.name)
ns='RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo'
openN='open IntegerPolyRootReplay IntegerPolyRootReplay.Packing SmallProjectiveCubicCut FirstFeedCircuit PackedCuts\nopen RKCert.Portable.SDIRK8DepthSevenRealDiagonals\n'
def start(*imports):
 return 'module\n\n'+''.join('public import RKCert.ReviewedNative.'+i+'\n'for i in imports)+'\n@[expose] public section\nnamespace '+ns+'\n'+openN
end='\nend '+ns+'\n'
def zp(p):return '['+','.join(str(int(n))for n in p)+']'
def name(n,ps,fin=True):
 return ('\ndef '+n+' : Fin 5 → ZP := fun i=>match i.val with\n' if fin else '\ndef '+n+' : ℕ → ZP\n')+''.join('  | '+(str(k)if not fin or k<4 else '_')+' => '+zp(p)+'\n' for k,p in enumerate(ps))+('  | _ => []\n' if not fin else '')
def write(n,s): (S/(n+'.lean')).write_text(s+end)
# The operative normalized inputs retain the original physical g (no basis replacement in Lean).
f=start('SDIRK8FirstFeedPolynomial','SDIRK8CutTensorMaterialA','GradedIntegralClockPivot')
f+=f'\ndef carrierScale : ℤ := {v.DS}\n'+name('clockNum',v.csn)
f+='''\ndef pivot1 : Pair Expr := pivot (firstEncoded s1234) (onCubic Expr.atom jPoly)
def pivot3 : Pair Expr := nextPivot s1234.ac (clockNum 1) carrierScale
def pivot4 : Pair Expr := nextPivot s1234.ad (clockNum 1) carrierScale
'''
write('SDIRK8FortyTwoClockData',f)
def radix(raw,slack):
 slots,bits=v.slotsbits(raw);return f'{1<<(bits+slack)} {slots}'
for k in [1,3,4]:
 up,n,fit,unit=v.line_data(k)
 f=start('SDIRK8FortyTwoClockData')+f'\nprivate def inv{k} : ZP := '+zp(up)+f'\nprivate def unt{k} : ℤ := {n}\n'
 flag='set_option maxRecDepth 8192 in\nset_option maxHeartbeats 2400000 in\n'
 f+=f'''\n{flag}private theorem fit_check : decodedCheck {radix(fit,200)}
    (.plus (.coeff carrierScale pivot{k}.x) (.times pivot{k}.z (.atom (clockNum {k})))) d42=true := by decide
{flag}private theorem unit_check : decodedCheck {radix(unit,200)}
    (.minus (.times pivot{k}.z (.atom inv{k})) (.atom [unt{k}])) d42=true := by decide

theorem fixed{k} {{K : Type*}} [Field K] [CharZero K] (g x : K) (root : eval d42 g=0)
    (law : Packing.read g pivot{k}.x+Packing.read g pivot{k}.z*x=0) :
    (carrierScale:K)*x=eval (clockNum {k}) g :=
  solve_pivot g x pivot{k} carrierScale unt{k} (clockNum {k}) inv{k} (by decide) law
    (read_eq_zero_of_decoded g root fit_check) (read_eq_zero_of_decoded g root unit_check)
'''
 write('SDIRK8FortyTwoClock'+str(k),f)
# Separate elementary product/linear stages; intermediate scalars are genuine positive integers.
f=start('SDIRK8FortyTwoClockData','FiveSiteIntegralCircuit','SDIRK8FivePrefixMoments')
f+=name('shiftMoment',v.mom,False)+name('eData',v.en)+name('vData',v.vn)+name('iData',v.In)+name('wData',v.Wn)
f+='\ndef defect0 : ZP := '+zp(v.ds0)+'\ndef defect1 : ZP := '+zp(v.ds1)+'\n'
for id,(a,b) in zip('EVIX',[v.ce,v.cv,v.ci,v.cw]):assert b==1;f+=f'def scale{id} : ℤ := {a}\n'
write('SDIRK8FortyTwoCardinalData',f)
for new,expr,arr,sc,normed in (
 ('Cards','FiveSiteCardinal.Circuit.cardE clockNum',v.es,v.ce,v.en),
 ('Moments','FiveSiteCardinal.Circuit.massE clockNum shiftMoment',v.vs,v.cv,v.vn),
 ('Lines','FiveSiteCardinal.Circuit.lineE clockNum vData defect0 defect1',v.Is,v.ci,v.In),
 ('Weights','FiveSiteCardinal.Circuit.prodE eData vData',v.Ws,v.cw,v.Wn)):
 col={'Cards':'E','Moments':'V','Lines':'I','Weights':'X'}[new];data={'Cards':'eData','Moments':'vData','Lines':'iData','Weights':'wData'}[new]
 f=start('SDIRK8FortyTwoCardinalData')
 f+=f'\nprivate def src (i : Fin 5) := {expr} i\n'
 for i,(a,b) in enumerate(zip(arr,normed)):
  f+=f'''\nset_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window{i} : decodedCheck {radix(a-b*sc[0],750 if new=="Lines" else 120)} (.minus (src {i}) (.coeff scale{col} (.atom ({data} {i})))) d42=true := by decide
'''
 f+=f'''\ntheorem checked{new} {{K : Type*}} [CommRing K] (g : K) (rt : eval d42 g=0) (i : Fin 5) :
    Packing.read g ({expr} i)=(scale{col}:K)*eval ({data} i) g := by
  have cases : ∀ i : Fin 5,i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4:=by decide
  rcases cases i with rfl|rfl|rfl|rfl|rfl
'''
 for i in range(5):f+=f'  · exact FiveSiteCardinal.Circuit.checked_read g rt window{i}\n'
 write('SDIRK8FortyTwo'+new,f)
f=start('SDIRK8FortyTwoCardinalData')
f+='\nprivate def lastNum : ZP := '+zp(v.tn)+'\nprivate def lastInv : ZP := '+zp(v.ti)+f'\nprivate def lastUnit : ℤ := {v.tc}\nprivate def lastLeft : ℤ := {v.ct[1]}\nprivate def lastRight : ℤ := {v.ct[0]}\n'
for nm,expression,raw in [('equalT','(.minus (.coeff lastLeft (FiveSiteCardinal.Circuit.totalE iData wData)) (.coeff lastRight (.atom lastNum)))',v.ct[1]*v.raw-v.ct[0]*v.tn),('unitT','(.minus (.times (.atom lastNum) (.atom lastInv)) (.atom [lastUnit]))',v.tn*v.ti-Z([v.tc]))]:
 f+=f'''\nset_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
private theorem {nm} : decodedCheck {radix(raw,150)} {expression} d42=true := by decide\n'''
f+='''
theorem contract_nonzero {K : Type*} [Field K] [CharZero K] (g : K) (rt : eval d42 g=0) :
    FiveSiteCardinal.contracted (fun i=>eval (iData i) g) (fun i=>eval (wData i) g)≠0 := by
  intro z
  have h:=read_eq_zero_of_decoded g rt equalT
  have u:=read_eq_zero_of_decoded g rt unitT
  simp only [Packing.read,FiveSiteCardinal.Circuit.totalE_read,z,mul_zero,zero_sub,neg_eq_zero] at h
  have pos : (lastRight:K)≠0:=by exact_mod_cast (by decide : lastRight≠0)
  have y:eval lastNum g=0:=(mul_eq_zero.mp h).resolve_left pos
  simp only [Packing.read,y,zero_mul,eval,mul_zero,add_zero,zero_sub,neg_eq_zero] at u
  exact (show (lastUnit:K)≠0 by exact_mod_cast (by decide : lastUnit≠0)) u
'''
write('SDIRK8FortyTwoSquareUnit',f)
f=start('SDIRK8FortyTwoCardinalData')
f+='''
private def G : Expr := .coeff carrierScale (.atom [0,1])
private def X : Expr := .atom (clockNum 1)
private def doubleClock : Expr := .minus (.coeff 2 X) G
private def dHead : Expr := .minus (.coeff 2 (.plus (.times G X) (.times (.minus X G) G))) (.times X X)
private def dSource : Expr := .times G G
'''
for nm,expr,num,raw in [('c2','doubleClock','clockNum 2',v.csn[2]),('d0','dSource','defect0',v.ds0),('d1','dHead','defect1',v.ds1)]:
 f+=f'\nset_option maxRecDepth 8192 in\nprivate theorem {nm}check : equalCheck {1<<(v.norm(raw).bit_length()+100)} {expr} (.atom ({num}))=true := by decide\n'
f+='''
theorem node0_read {K : Type*} [CommRing K] (g : K) :
    eval (clockNum 0) g=(carrierScale:K)*g := by
  change eval [0,carrierScale] g=_
  simp [eval,mul_comm]

theorem node2_read {K : Type*} [CommRing K] (g x : K) (p : (carrierScale:K)*x=eval (clockNum 1) g) :
    eval (clockNum 2) g=(carrierScale:K)*(2*x-g) := by
  have e:=eq_of_packed g c2check
  simp only [doubleClock,G,X,Packing.read,eval,mul_zero,add_zero,Int.cast_zero,Int.cast_one,mul_one,zero_add] at e
  rw [←e,←p]
  ring

theorem defects_read {K : Type*} [CommRing K] (g x : K) (p : (carrierScale:K)*x=eval (clockNum 1) g) :
    eval defect0 g=(carrierScale:K)^2*g^2 ∧
    eval defect1 g=(carrierScale:K)^2*(2*(g*x+(x-g)*g)-x^2) := by
  have e:=eq_of_packed g d0check
  have h:=eq_of_packed g d1check
  simp only [dSource,dHead,G,X,Packing.read,eval,mul_zero,add_zero,Int.cast_zero,Int.cast_one,mul_one,zero_add] at e h
  constructor
  · rw [←e];ring
  · rw [←h,←p];ring
'''
f=f.replace('import RKCert.ReviewedNative.SDIRK8FortyTwoCardinalData\n','import RKCert.ReviewedNative.SDIRK8FortyTwoCardinalData\nimport Mathlib.Tactic.Ring\n')
f+='\ndef momentScale : ℤ := 74088000\n'
for k,mk in enumerate(v.mom):
 f+=f'\nprivate theorem mt{k} : equalCheck {1<<(v.norm(mk).bit_length()+20)} (.coeff (momentScale*carrierScale^{k}) (.atom (FivePrefix.momentCoeffs {k}))) (.atom (shiftMoment {k}))=true := by decide\n'
f+='''
theorem moments_read {K : Type*} [CommRing K] (g : K) (k : ℕ) :
    eval (shiftMoment k) g=(momentScale:K)*(carrierScale:K)^k*FivePrefix.M g k := by
  match k with
'''
for k in range(5):
 f+=f'  | {k} => simpa only [Packing.read,Int.cast_mul,Int.cast_pow,FivePrefix.M] using (eq_of_packed g mt{k}).symm\n'
f+='  | k+5 => simp only [shiftMoment,FivePrefix.M,FivePrefix.momentCoeffs,eval,mul_zero]\n'
write('SDIRK8FortyTwoInputs',f)

files=sorted(S.glob('*.lean'))
for f in files: assert f.read_bytes()==(args.source_root/f.name).read_bytes(),f.name
print('byte matched',len(files),'generated native integer carriers, pivot and square arithmetic modules')
