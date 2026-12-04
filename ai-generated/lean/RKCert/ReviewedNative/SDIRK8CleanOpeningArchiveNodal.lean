module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveHead
public import RKCert.ReviewedNative.SDIRK8CleanOpeningScalarRows
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Both archived signed nodal entries have the same homogeneous
scaling relative to the paid scalar rows. Clock-pair relations are
used as equalities, even when their second coordinate is zero. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
open IntegralWord SmallProjectiveCubicCut ShiftedWords

theorem marked_archive_flow_pays {K : Type*} [Field K] [CharZero K] (g v : K)
    (w : List (K×Pair K)) (tail : List (Option K)) (budget : w.length+tail.length≤5)
    (actual : ∀ p∈w,p.2.x=p.2.z*p.1) :
    g^3*signedArchiveFlow g v ((w.map fun p=>some p.2)++tail.map affine) 0=
      (80640:K)*(w.map fun p=>p.2.z).prod*
        signedRawProfile g (g*v) ((w.map fun p=>Letter.mark p.1)++tail.map (markCode g)) := by
  let hom:=w.map fun p=>some p.2
  let ordinary:=w.map fun p=>some (⟨p.1,1⟩:Pair K)
  let scale:=(w.map fun p=>p.2.z).prod
  have scaleTail (r : List (Option (Pair K))) :
      flow g ((hom++tail.map affine)++r) 0=scale*flow g ((ordinary++tail.map affine)++r) 0:=by
    simpa only [List.append_assoc] using
      (homogeneous_clock_prefix g w (tail.map affine++r) 0 actual)
  have scaleHead : signedArchiveFlow g v (hom++tail.map affine) 0=
      scale*signedArchiveFlow g v (ordinary++tail.map affine) 0 := by
    unfold signedArchiveFlow
    rw [scaleTail [some ⟨1-g-g*v,1⟩,none],scaleTail [none,none]]
    ring
  have h:=signed_archive_flow_pays g v ((w.map fun p=>some p.1)++tail)
    (by simpa only [List.length_append,List.length_map] using budget)
  have headRead : g^3*signedArchiveFlow g v (ordinary++tail.map affine) 0=
      (80640:K)*signedRawProfile g (g*v) ((w.map fun p=>Letter.mark p.1)++tail.map (markCode g)) := by
    have af : (affine ∘ (fun p : K×Pair K=>some p.1))=
        (fun p=>some (⟨p.1,1⟩:Pair K)):=rfl
    have mc : (markCode g ∘ (fun p : K×Pair K=>some p.1))=
        (fun p=>Letter.mark p.1):=rfl
    simpa only [ordinary,List.map_append,List.map_map,af,mc] using h
  change g^3*signedArchiveFlow g v (hom++tail.map affine) 0=_
  rw [scaleHead]
  linear_combination scale*headRead

variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

def archivedInteriorMarks (F : Frame A b g) (pairs : Fin 6→Pair K) (i : Fin 4) :
    List (K×Pair K) :=
  ((List.finRange 5).filter (fun j=>decide (j.val≠i.val))).map
    (fun j=>(nodes A (stageDeck F 5 (by decide) j),pairs ⟨j.val,by have h:=j.isLt;omega⟩))

def archivedSixMarks (F : Frame A b g) (pairs : Fin 6→Pair K) (i : Fin 4) :=
  (nodes A (F.spine.node 6),pairs 5)::archivedInteriorMarks F pairs i

def archivedNodalE (F : Frame A b g) (pairs : Fin 6→Pair K) (i : Fin 4) :=
  g*(pairs ⟨i.val,by have h:=i.isLt;omega⟩).z*
    signedArchiveFlow g (F.u/g) ((archivedSixMarks F pairs i).map fun p=>some p.2) 0

def archivedNodalO (F : Frame A b g) (pairs : Fin 6→Pair K) (i : Fin 4) :=
  let p:=pairs ⟨i.val,by have h:=i.isLt;omega⟩
  let q:=pairs 5
  (p.x*q.z-p.z*q.x)*
    signedArchiveFlow g (F.u/g) ((archivedInteriorMarks F pairs i).map (fun r=>some r.2)++[none]) 0

def archivedNodalScale (F : Frame A b g) (pairs : Fin 6→Pair K) (i : Fin 4) :=
  (40320:K)*(pairs ⟨i.val,by have h:=i.isLt;omega⟩).z*
    ((archivedSixMarks F pairs i).map fun p=>p.2.z).prod

theorem archived_nodal_common_scale (F : Frame A b g) (ng : g≠0)
    (pairs : Fin 6→Pair K) (i : Fin 4)
    (valid : ∀ j,(pairs j).x=(pairs j).z*nodes A (stageDeck F 6 (by decide) j)) :
    g^3*archivedNodalE F pairs i=archivedNodalScale F pairs i*scalarAcceleratorRead F i ∧
    g^3*archivedNodalO F pairs i=archivedNodalScale F pairs i*scalarFollowerRead F i := by
  let v:=F.u/g
  let w:=archivedInteriorMarks F pairs i
  let W:=archivedSixMarks F pairs i
  let a:=nodes A (F.spine.node 6)
  let x:=nodes A (F.spine.node (firstFourSite i))
  let p:=pairs ⟨i.val,by have h:=i.isLt;omega⟩
  let q:=pairs 5
  let scale:=(w.map fun r=>r.2.z).prod
  have shift : g*v=F.u:=by dsimp only [v];rw [mul_comm,div_mul_cancel₀ _ ng]
  have len : w.length=4:=by fin_cases i <;> rfl
  have hasClock : ∀ r∈w,r.2.x=r.2.z*r.1 := by
    intro r mem
    unfold w archivedInteriorMarks at mem
    obtain ⟨j,_,rfl⟩:=List.mem_map.mp mem
    exact valid ⟨j.val,by have h:=j.isLt;omega⟩
  have at6 : q.x=q.z*a:=valid 5
  have atI : p.x=p.z*x:=valid ⟨i.val,by have h:=i.isLt;omega⟩
  have hasAll : ∀ r∈W,r.2.x=r.2.z*r.1 := by
    intro r mem
    change r∈(a,q)::w at mem
    rcases List.mem_cons.mp mem with e|rest
    · rw [e]
      exact at6
    · exact hasClock r rest
  have readTags : (w.map fun r=>Letter.mark r.1)=(interiorTags F i).map Letter.mark:=by
    simp only [w,archivedInteriorMarks,interiorTags,List.map_map]
    rfl
  have readAll : (W.map fun r=>Letter.mark r.1)=(a::interiorTags F i).map Letter.mark:=by
    change List.map (fun r=>Letter.mark r.1) ((a,q)::w)=_
    simp only [List.map_cons,readTags]
  have allLen : W.length=5:=by change w.length+1=5;rw [len]
  have gateE:=marked_archive_flow_pays g v W [] (by simp only [allLen,List.length_nil,Nat.add_zero];decide) hasAll
  have gateO:=marked_archive_flow_pays g v w [none]
    (by simp only [len,List.length_cons,List.length_nil];decide) hasClock
  simp only [List.map_nil,List.append_nil,readAll,shift] at gateE
  simp only [List.map_cons,List.map_nil,affine,markCode,readTags,shift] at gateO
  have det : p.x*q.z-p.z*q.x=(p.z*q.z)*(x-a):=by rw [atI,at6];ring
  constructor
  · change g^3*(g*p.z*signedArchiveFlow g v (W.map fun r=>some r.2) 0)=
      ((40320:K)*p.z*(W.map fun r=>r.2.z).prod)*
        (2*g*signedRawProfile g F.u ((a::interiorTags F i).map Letter.mark))
    linear_combination (g*p.z)*gateE
  · change g^3*((p.x*q.z-p.z*q.x)*signedArchiveFlow g v ((w.map fun r=>some r.2)++[none]) 0)=
      ((40320:K)*p.z*(q.z*scale))*
        (2*(x-a)*signedRawProfile g F.u ((interiorTags F i).map Letter.mark++[.hop g]))
    rw [det]
    linear_combination (p.z*q.z*(x-a))*gateO

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
