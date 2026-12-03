"""Generate the short packed-arithmetic receipts and the physical compilation interfaces."""
from cells import NS,module
from pathlib import Path
import sys
out=Path(sys.argv[1]);pairs=[('strict','mass'),('strict','clock'),('mass','clock')]
for xname,z,n in [('One',688128,22),('Two',462422016,24)]:
    imps=[]
    for q,(a,b) in enumerate(pairs):
        nm=f'SDIRK8SinglePaid{xname}Pair{q}'
        txt=f'''open Graded.VerticalSexticProjection
open IntegerPolyRootReplay.Packing.GridCircuit

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
theorem {xname.lower()}Pair{q} :
    GridCircuit.check (identity data{xname} .{a} .{b} ({xname}.forms {q}) {z} {n}) = true := by decide
'''
        (out/(nm+'.lean')).write_text(module(['SDIRK8SingleVerticalSexticCircuit',f'SDIRK8SinglePaid{xname}Data',f'SDIRK8SingularProjection{xname}Data'],txt));imps.append(nm)
    reads=[];body='variable {K : Type*} [Field K] [CharZero K]\n\n'
    for side in ['Front','Rear']:
        direct=side=='Front'; front=str(direct).lower();r='g' if xname=='One' else '(2*g)'
        t,u=(r,'(v*g)') if direct else ('(v*g)',r)
        body+=f'''theorem table{xname}{side} (g v a : K) :
    litCell {front} g {t} {u} a = modelTable data{xname} g v a := by
  funext k i j
  cases k <;> cases i <;> cases j
'''
        for k in ['Hop','Mass','Clock']:
            for i in range(2):
                reads.append(f'SDIRK8SinglePaid{xname}{side}{k}{i}')
                for j in range(2):body+=f'  · exact read{xname}{side}{k}{i}{j} g v a\n'
        body+='\n'
    (out/(f'SDIRK8SinglePaid{xname}Tables.lean')).write_text(module(['SDIRK8SingleVerticalSexticCircuit']+reads,body))
    txt='open Graded.VerticalSexticProjection\nvariable {K : Type*} [Field K] [CharZero K]\n\n'
    txt+=f'''theorem actual{xname}_at_chart (g v : K) (ng : g ≠ 0) (v0 : v ≠ 0) (v1 : v ≠ 1) (v2 : v ≠ 2)
    (source : ∀ i j,twoPoint (modelTable data{xname} g v 0) (modelTable data{xname} g v 1) i j = 0) :
    (∀ r,Bivariate.value g v ({xname}.forms r) = 0) ∧ eval {xname}.diagonal g = 0 := by
  have roots (r : Fin 3) : Bivariate.value g v ({xname}.forms r) = 0 := by
    fin_cases r
'''
    for q,(a,b) in enumerate(pairs):
        txt+=f'    · exact archived_zero _ .{a} .{b} _ {z} {n} g v (by norm_num) ng v0 v1 v2 (source _ _) {xname.lower()}Pair{q}\n'
    txt+=f'  exact ⟨roots,{xname}.diagonal_at_common_root g v ng roots⟩\n\n'
    for side in ['Front','Rear']:
        direct=side=='Front'; front=str(direct).lower();r='g' if xname=='One' else '(2*g)'
        t,u=(r,'(v*g)') if direct else ('(v*g)',r)
        txt+=f'''theorem {xname.lower()}{side}_at_original (g v : K) (ng : g ≠ 0) (v0 : v ≠ 0) (v1 : v ≠ 1) (v2 : v ≠ 2)
    (h : ∀ i j,eliminant i j {front} g {t} {u} = 0) :
    (∀ r,Bivariate.value g v ({xname}.forms r) = 0) ∧ eval {xname}.diagonal g = 0 := by
  apply actual{xname}_at_chart g v ng v0 v1 v2
  intro i j
  rw [← table{xname}{side} g v 0,← table{xname}{side} g v 1]
  exact twoPoint_original_zero h i j

'''
    (out/(f'SDIRK8SinglePaid{xname}Original.lean')).write_text(module(imps+[f'SDIRK8SinglePaid{xname}Tables',f'SDIRK8SingularProjection{xname}Exit'],txt))
