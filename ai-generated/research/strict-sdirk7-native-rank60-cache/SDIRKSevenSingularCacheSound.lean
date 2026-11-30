module
public import SDIRKSevenSingularCacheProgram

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

private theorem list_val_inj {α : Type} {p : α→Prop} {xs ys : List (Subtype p)}
    (h : xs.map Subtype.val=ys.map Subtype.val) : xs=ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq] at h
      rw [Subtype.ext h.1,ih h.2]

theorem singularCacheEq_sound {x y : SingularZVec}
    (h : singularCacheEq x y=true) : x=y :=
  Subtype.ext (list_val_inj (of_decide_eq_true h))

theorem singularCachePolyEq_sound {x y : List SingularZVec}
    (h : singularCachePolyEq x y=true) : x=y := by
  have h' := of_decide_eq_true h
  change x.map (fun a=>a.val.map Subtype.val)=y.map (fun a=>a.val.map Subtype.val) at h'
  clear h
  induction x generalizing y with
  | nil => cases y <;> simp_all
  | cons a as ih =>
    cases y with
    | nil => simp at h'
    | cons b bs =>
      simp only [List.map_cons,List.cons.injEq] at h'
      rw [Subtype.ext (list_val_inj h'.1),ih h'.2]

theorem singularUnitWithRel_original (front : Bool) (d : SingularUnitCertificate) :
    singularUnitWithRel front d (singularYRel front)=singularUnitPassed front d := rfl

/-- Each stage earns exact equality, even of the bounded raw representatives.
This rewrites the *original* checker to the last four small products, rather
than replacing the native endpoint's arithmetic premise. -/
theorem singularUnitPassed_of_cache (front : Bool) (d : SingularUnitCertificate) (c : SingularUnitCache)
    (hr : singularCacheCheckRel front c=true)
    (hg : singularCacheCheckGap front d c=true)
    (hc : singularCacheCheckCore front d c=true)
    (hx : ∀ i,singularCacheCheckX front d c i=true)
    (he : ∀ i,singularCacheCheckPower front c i=true)
    (hp : ∀ i,singularCacheCheckPoly front c i=true)
    (hw : ∀ i,singularCacheCheckW front c i=true)
    (ha : ∀ i,singularCacheCheckAdjoints front c i=true)
    (hs : ∀ i,singularCacheCheckTerms front c i=true)
    (hf : singularCacheCheckFinal front d c=true) :
    singularUnitPassed front d=true := by
  letI : Arithmetic SingularZVec := singularCacheOps front c.rel
  let z := singularCacheZInput front d
  let u := singularCacheUInput front
  have rel : singularYRel front=c.rel := singularCacheEq_sound hr
  rw [←singularUnitWithRel_original,rel]
  simp only [singularCacheCheckGap,Bool.and_eq_true] at hg
  have ga : singularCacheHorner front d false=c.a := singularCacheEq_sound hg.1.1
  have gb : singularCacheHorner front d true=c.b := singularCacheEq_sound hg.1.2
  have gv : -c.a*singularZVecVal d.gapInv=c.v := singularCacheEq_sound hg.2
  simp only [singularCacheCheckCore,Bool.and_eq_true] at hc
  have t : singularTapeScale front z u c.v=c.T := singularCacheEq_sound hc.1.1.1.1
  have h : z*c.T=c.H := singularCacheEq_sound hc.1.1.1.2
  have k : singularTapeK c.v=c.K := singularCacheEq_sound hc.1.1.2
  have p : singularTapePhi₂ u=c.P := singularCacheEq_sound hc.1.2
  have q : singularTapePhi₃ front u=c.Q := singularCacheEq_sound hc.2
  have x : singularTapeNodes front z u c.v=c.X :=
    funext (fun i=>singularCacheEq_sound (hx i))
  have fE : (fun i : Fin 7=>c.H⇈i.val)=c.E :=
    funext (fun i=>singularCacheEq_sound (he i))
  have fW : singularTapeW c.H c.X=c.W := by
    funext i
    unfold singularTapeW fixedMeanSix
    rw [singularCachePolyEq_sound (hp i)]
    change singularCacheMean (c.C i) (fun j=>c.H⇈j.val)=c.W i
    rw [fE]
    exact singularCacheEq_sound (hw i)
  have hAdj := ha
  simp only [singularCacheCheckAdjoints,Bool.and_eq_true] at hAdj
  have fD : singularTapeD c.X=c.D :=
    funext (fun i=>singularCacheEq_sound (hAdj i).1.1.1)
  have fR : singularTapeR c.X c.W c.K=c.R :=
    funext (fun i=>singularCacheEq_sound (hAdj i).1.1.2)
  have fM : singularTapeM c.X c.W c.R c.P c.Q=c.M :=
    funext (fun i=>singularCacheEq_sound (hAdj i).1.2)
  have fDW : (fun i=>c.D i*c.W i)=c.DW :=
    funext (fun i=>singularCacheEq_sound (hAdj i).2)
  have fSq : singularCacheTerm c=c.Sq :=
    funext (fun i=>singularCacheEq_sound (hs i))
  have sq : singularSquareBody c.X c.W c.K c.P c.Q=ghostSum (singularPeers.map c.Sq) := by
    unfold singularSquareBody
    simp only [singularCache_eq,fD,fR,fM,fDW]
    change ghostSum (singularPeers.map (singularCacheTerm c))=_
    rw [fSq]
  have guard : singularGuardTape front z u c.v=c.T*c.K*singularProd (singularPeers.map c.W) := by
    unfold singularGuardTape
    simp only [singularCache_eq,t,h,x,fW,k]
  have square : singularGateTape front z u c.v=ghostSum (singularPeers.map c.Sq) := by
    unfold singularGateTape
    simp only [singularCache_eq,t,h,x,fW,k,p,q,sq]
  change (singularZIsOne front ((singularScaleInt front:SingularZVec)*numR d.leadInv) &&
    singularZIsOne front (singularCacheHorner front d true*singularZVecVal d.gapInv) &&
    singularZIsOne front (singularGuardTape front z u (-singularCacheHorner front d false*singularZVecVal d.gapInv)*
      singularZVecVal d.guardInv) &&
    singularZIsOne front (singularGateTape front z u (-singularCacheHorner front d false*singularZVecVal d.gapInv)*
      singularZVecVal d.squareInv))=true
  rw [ga,gb,gv,guard,square]
  exact hf

#print axioms singularUnitPassed_of_cache

theorem singularCacheAll7_sound {f : Fin 7→Bool} (h : singularCacheAll7 f=true) :
    ∀ i,f i=true := by
  intro i
  have m : f i ∈ List.ofFn f := List.mem_ofFn.mpr ⟨i,rfl⟩
  exact (List.all_eq_true.mp h) _ m

theorem singularUnitPassed_of_composed_cache (front : Bool) (d : SingularUnitCertificate)
    (c : SingularUnitCache) (hs : singularCacheScalars front d c=true)
    (hc : singularCacheCardinals front c=true) (ht : singularCacheTerminal front d c=true) :
    singularUnitPassed front d=true := by
  simp only [singularCacheScalars,Bool.and_eq_true] at hs
  simp only [singularCacheCardinals,Bool.and_eq_true] at hc
  simp only [singularCacheTerminal,Bool.and_eq_true] at ht
  exact singularUnitPassed_of_cache front d c hs.1.1.1 hs.1.1.2 hs.1.2
    (singularCacheAll7_sound hs.2) (singularCacheAll7_sound hc.1.1)
    (singularCacheAll7_sound hc.1.2) (singularCacheAll7_sound hc.2)
    (singularCacheAll7_sound ht.1.1) (singularCacheAll7_sound ht.1.2) ht.2

#print axioms singularUnitPassed_of_composed_cache

end RKResearch.Certified.MixedResidue.AAFour
end
