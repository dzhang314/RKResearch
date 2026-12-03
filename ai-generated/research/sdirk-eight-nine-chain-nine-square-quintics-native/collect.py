"""Generate the specialization of every normalized square and cofactor sample."""
from pathlib import Path
import argparse,importlib.util
r=Path(__file__).resolve().parent;src=r.parents[1]/'lean/RKCert/ReviewedNative'
sp=importlib.util.spec_from_file_location('native_coefficients',r/'generate.py');g=importlib.util.module_from_spec(sp);sp.loader.exec_module(g)
def emit(data,out,force):
 C=g.fit.clock.Chart(data);x=C.x;rep=2-x;tag=C.tag;f='pencil'+('Three'if C.d==3 else'Twelve')+str(x);pre='SDIRK8NineQuint'+tag
 def save(name,parents,body):
  p=out/(pre+name+'.lean');a=(C.prefix(parents)+'open OriginalMarkFit MarkedQuadrature MarkedQuadrature.NineFit SixAffineProducts\nvariable {K : Type*} [Field K] [CharZero K] {g y z : K}\n\n'+body+C.tail()).strip()+'\n'
  if force:p.write_text(a)
  else:assert p.read_text()==a,p
 p=f'(p : Section {f} law yr g y z)'
 for k in [0,1]:
  body=f'''theorem curve_{k} {p} (t : K) :
    squareTerms late {rep} (readVec sites g z) (earlyFactor g (g*{x}))
      (affine (readVec wZero g z) (readVec wSlope g z) t)
      (affine (readVec hZero g z) (readVec hSlope g z) t) {k}=
      powerRead (fun i=>val (quint{k} i) g z) t := by
  have shift : (({x}:ℤ):K)=({x}:K):=by norm_num
  have opening : (fun i=>val (openForm law {x} i) g z)=earlyFactor g (g*{x}):=by
    funext i
    change val _ _ _=Graded.DelayedRatio.Factor g (g*{x}) i.val
    simpa only [shift] using openForm_val law {x} i g z p.quadratic
  have coefficient : (fun i=>val (mult{k} i) g z)=multiplier {rep} (readVec sites g z) (earlyFactor g (g*{x})) {k}:=by
    funext i
    have m:=(reflect_eq _ _ _ g z p.base (mult_{k} i)).symm.trans (multForm_val law {x} {rep} sites {k} i g z p.quadratic)
    rw [opening] at m
    exact m
  have sample (j : Fin 7) : val (sampleSum law mult{k} wZero wSlope hZero hSlope (j.val:ℤ)) g z=
      val (vectorSample quint{k} (j.val:ℤ)) g z:=by
    fin_cases j
'''
  for i in range(7):body+=f'    · exact reflect_eq _ _ _ g z p.base square_{k}_{i}\n'
  body+=f'''  apply seven_original_squares
  intro j
  simpa only [Int.cast_natCast] using original_sample p.quadratic {rep} (readVec sites g z)
    (earlyFactor g (g*{x})) mult{k} wZero wSlope hZero hSlope quint{k} {k} (j.val:ℤ) coefficient (sample j)
'''
  save('Curve'+str(k),[pre+'Multiplier'+str(k)]+[pre+f'Sample{k}{i}'for i in range(7)]+['SDIRK8NineOriginalSampleTransfer'],body)
 body=f'''theorem bezout_samples {p} (i : Fin 10) :
    powerAt (fun j=>val (bez0 j) g z) (i.val:K)*powerAt (fun j=>val (quint0 j) g z) (i.val:K)+
      powerAt (fun j=>val (bez1 j) g z) (i.val:K)*powerAt (fun j=>val (quint1 j) g z) (i.val:K)=1:=by
  have row (j : Fin 10) : val (twoProducts law bez0 bez1 quint0 quint1 (j.val:ℤ)) g z=val (castP [1]) g z:=by
    fin_cases j
'''
 for i in range(10):body+=f'    · exact reflect_eq _ _ _ g z p.base unit_{i}\n'
 body+='  simpa only [Int.cast_natCast] using original_unit_sample p.quadratic bez0 bez1 quint0 quint1 (i.val:ℤ) (row i)\n'
 save('Bezout',[pre+'Unit'+str(i)for i in range(10)]+['SDIRK8NineOriginalSampleTransfer'],body)
 final=f'''theorem fitted_false {{c w h : Fin 9→K}} {{g y : K}}
    (fit : FittedFiber {f} law yr sites wZero wSlope hZero hSlope {rep} c (earlyFactor g (g*{x})) w h g y) : False := by
  obtain ⟨z,p,coord,paid⟩:=fit
  subst c
  let t:=moment w (readVec sites g z) 8-(1:K)/9
  apply quintics_coprime _ _ _ _ (bezout_samples p) t
  · exact (curve_0 p t).symm.trans (paid.centered 0 (by decide))
  · exact (curve_1 p t).symm.trans (paid.centered 1 (by decide))
'''
 save('NoFit',[pre+'Curve0',pre+'Curve1',pre+'Bezout'],final)
 print('phase',x,'degree',C.d,'both unselected physical square polynomials and normalized original cofactor identity specialize unconditionally on the full carrier.')
if __name__=='__main__':
 ap=argparse.ArgumentParser();ap.add_argument('--out',type=Path);a=ap.parse_args()
 for c in g.fit.clock.inputs():emit(c,a.out or src,a.out is not None)
