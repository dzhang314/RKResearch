module

public import RKCert.ReviewedNative.SDIRK8AcceleratedFiveWindow
public import RKCert.ReviewedNative.SDIRK8OriginalThreeMarkedGates

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.FiveFlag
open GradedPathHeight ShiftedWords Ranged CenteredRead
variable {K : Type*} [Field K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

def tags (F : Frame A b g) (e : List (Fin 9)) : List (ℕ×K) :=
  e.map (fun k=>(k.val,nodes A (F.spine.node k)))

theorem tags_true (F : Frame A b g) {m : Fin 9} (D : Profile (edgeMatrix A g) b 8)
    (one : ∀r : Fin 9,r≠m → D.Alone r.val (F.spine.node r)) {e : List (Fin 9)}
    (guard : ∀r∈e,r≠m) : Honest D (nodes A) (tags F e) := by
  rintro _ hp i ai hi
  obtain ⟨k,mem,rfl⟩:=List.mem_map.mp hp
  exact congrArg (nodes A) ((one k (guard k mem)).2.2 i ai hi)

def Flags (F : Frame A b g) (m : Fin 9) : Prop :=
  ∀ k : Fin 9,k≠m → ∀e t : List (Fin 9),
    (∀j∈e,j≠m ∧ j.val<k.val) → (∀j∈t,j≠m ∧ k.val<j.val) →
    (3≤k.val → polar (front g F.leftShift) 3 8 (tags F e) (tags F t)=0) ∧
    (k.val≤5 → polar (rear g F.rightShift) 0 5 (tags F e) (tags F t)=0)

variable [CharZero K]

theorem at_placement (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (m : Fin 9) (ml : 3≤m.val) (mu : m.val≤5)
    (left : F.incoming≤m.val) (right : m.val+F.outgoing≤8) : Flags F m := by
  obtain ⟨D,j,eq,_,_,_,one⟩:=F.interior_layout o lo ng hd m.val left right
  have same : j=m:=Fin.ext eq
  subst j
  have caps:=F.end_controls o lo ng hd ml mu D one
  intro k nk e t he ht
  apply both F o D caps (one k nk) _ _ (tags_true F D one (fun i hi=>(he i hi).1))
    (tags_true F D one (fun i hi=>(ht i hi).1))
  · intro h mem
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp mem
    exact (he i hi).2
  · intro h mem
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp mem
    exact (ht i hi).2

theorem actual_flags (o : HasOrder 8 A b) (w : s≤10) (lo : A.IsLowerTriangular)
    (g : K) (ng : g≠0) (hd : ∀i,A i i=g) (no : ∀i,¬Steps (edgeMatrix A g) b 9 i) :
    ∃ F : Frame A b g,∀m : Fin 9,3≤m.val → m.val≤5 → F.incoming≤m.val → m.val+F.outgoing≤8 →
      Flags F m := by
  obtain ⟨F⟩:=physical_frame o w lo g ng hd no
  exact ⟨F,at_placement F o lo ng hd⟩

end RKResearch.Certified.Graded.DepthEight.FiveFlag
