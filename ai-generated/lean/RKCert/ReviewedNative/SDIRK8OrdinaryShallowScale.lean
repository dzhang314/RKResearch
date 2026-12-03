module

public import RKCert.ReviewedNative.SDIRK8FirstFeedModel
public import RKCert.ReviewedNative.SDIRK8ForwardTwinReads

@[expose] public section
namespace RKResearch.Certified.Graded.FrontRead
open ShiftedWords CubicReads RearRead
open scoped Matrix
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1)→K} {g : K}

def Scale (A : Matrix (Fin (s+1)) (Fin (s+1)) K) (g B : K) :=
  ∀ i,g^2*shift A g i*D2 A i=B*hop A g (D2 A) i

theorem scale_exists (o : HasOrder 8 A b) (width : s+1≤10) (low : A.IsLowerTriangular)
    (nz : g≠0) (hd : ∀ j,A j j=g) : ∃ B : K,Scale A g B := by
  obtain ⟨y,_,_,law⟩:=(physical_identities o width low g nz hd).1
  refine ⟨firstQuadratic g (nodes A y),?_⟩
  intro i
  have given:=congrFun law i
  change g^2*(nodes A i*D2 A i-g*D2 A i)=firstQuadratic g (nodes A y)*(mat A (D2 A) i-g*D2 A i) at given
  rw [hop,edge_apply]
  change g^2*(nodes A i-g*1)*D2 A i=firstQuadratic g (nodes A y)*(mat A (D2 A) i-g*D2 A i)
  linear_combination given

omit [CharZero K] in
theorem window_scale {B a c p q r : K} {z u v k : Fin (s+1)}
    (W : TwinWindow (hop A g) z u v k a c p q r) (nz : g≠0) (law : Scale A g B)
    (h0 : shift A g z=0) (hu : shift A g u≠0) (hv : shift A g v≠0) :
    D2 A z=g^2 ∧ D2 A u=B ∧ D2 A v=B := by
  let h:=shift A g
  have dz : D2 A z=g^2:=by
    rw [shifted_defect,h0,show (edgeMatrix A g *ᵥ shift A g) z=0 from W.at0 _]
    ring
  have feed {i : Fin (s+1)} {w : K} (only : ∀ x,hop A g x i=w*x z) (hn : h i≠0) : D2 A i=B:=by
    have at1 : h i=w:=by
      change shift A g i=w
      rw [←first_hop,only]
      exact mul_one w
    have relation:=law i
    rw [only,dz] at relation
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 nz) hn)
    change g^2*shift A g i*D2 A i=g^2*shift A g i*B
    rw [←show h i=w from at1] at relation
    linear_combination relation
  exact ⟨dz,feed W.left hu,feed W.right hv⟩

omit [CharZero K] in
theorem actual_shifted_hop_defect (A : Matrix (Fin (s+1)) (Fin (s+1)) K) (g : K) (i : Fin (s+1)) :
    let h:=shift A g
    let M:=hop A g
    M (D2 A) i=g^2*h i+(2*g)*M h i+2*M (M h) i-M (h^2) i := by
  let h:=shift A g
  let M:=hop A g
  have de : D2 A=g^2 • (1:Fin (s+1)→K)+(2*g) • h+(2:K) • M h-h^2:=by
    funext j
    have v:=shifted_defect A g j
    change D2 A j=g^2*1+2*g*h j+2*M h j-(h j)^2
    change D2 A j=g^2+2*g*h j+2*M h j-(h j)^2 at v
    linear_combination v
  change M (D2 A) i=g^2*h i+(2*g)*M h i+2*M (M h) i-M (h^2) i
  have first : M (1:Fin (s+1)→K)=h:=first_hop A g
  rw [de,map_sub,map_add,map_add,map_smul,map_smul,map_smul,first]
  rfl

/-- On any actual clean coordinate with (N³1)ᵢ=0 and a nonzero
quadratic scale, the homogeneous cubic follows directly from the two
ordinary order-three equations. No donor tap is divided out. -/
theorem shallow_clean_cubic (o : HasOrder 8 A b) (width : s+1≤10) (low : A.IsLowerTriangular)
    (nz : g≠0) (hd : ∀ j,A j j=g) {B : K} (law : Scale A g B) (lb : B≠0)
    {i : Fin (s+1)} (clean : D2 A i=0) (early : hop A g (hop A g (shift A g)) i=0) :
    let x:=shift A g i
    x^3-6*g*x^2+3*g^2*x+4*g^3=0 := by
  let h:=shift A g
  let M:=hop A g
  have z:=law i
  rw [clean,mul_zero] at z
  have md : M (D2 A) i=0:=(mul_eq_zero.mp z.symm).resolve_left lb
  have z1:=shifted_defect A g i
  rw [clean] at z1
  change 0=g^2+2*g*h i+2*M h i-(h i)^2 at z1
  have z2:=congrFun (recenter A g (physical_identities o width low g nz hd).2) i
  change 2*M (h^2) i=M (M h) i+h i*M h i at z2
  rw [early,zero_add] at z2
  have z3:=actual_shifted_hop_defect A g i
  change M (D2 A) i=g^2*h i+2*g*M h i+2*M (M h) i-M (h^2) i at z3
  rw [md,early,mul_zero,add_zero] at z3
  change (h i)^3-6*g*(h i)^2+3*g^2*h i+4*g^3=0
  linear_combination (h i-4*g)*z1 -2*z2 +4*z3

end RKResearch.Certified.Graded.FrontRead
