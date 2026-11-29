module

public import RKCert.ReviewedNative.DIRK11AllPrimitives
public import RKCert.ReviewedNative.DIRK11NextBush

@[expose] public section

/-! Exact native order 11 from the normalized literal reverse rows.
No primitive, weighted-support rank, or abstract adjoint premise is
taken as input. The remaining inputs specify actual finite rows. -/
namespace RKResearch.Certified.Graded.DualMoment11.Jacobi

open Polynomial
open scoped Polynomial Matrix
variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]

/-- The literal span data, still requiring the final evaluation of the
reverse row solves for the specific real branch. -/
structure LiteralReads (A : Matrix ι ι K) (b g t : ι→K) (o : ι)
    (S : SupportGeometry b g t o) (a : Fin 6) (P : K[X]) where
  clock : ∀ i, nodes A i=1-t i
  originClock : t o=1
  zeroRow : ∀ i, A o i=0
  ghostOrigin : ∀ j, S.ghost j≠o
  ghostUnweighted : ∀ j, b (S.ghost j)=0
  weighted : ∀ k≤4, ∃ F : K[X], (k<2 → F=0) ∧ F.natDegree≤k-2 ∧
    mat A.transpose (b*t^k)=(((k+1:ℕ):K)⁻¹) • (b*t^(k+1)) + g*nodal t F
  V : ∀ k≤2, ∃ T : K[X], ∃ ν e : K, T.natDegree≤k+1 ∧ (k<2 → ν=0) ∧
    mat A.transpose ((g-b*nodal t P)*t^k) =
      g*nodal t T-b*nodal t (primitive (P*X^k))+
        ν • (b*nodal t (X*J4))+e • Pi.single o 1
  radau : ∃ x y γ : K, x+y=6/5 ∧ x*y=3/10 ∧ x≠0 ∧ y≠0 ∧ x≠y ∧
    nodes A (S.pure a)=γ ∧ nodes A (S.ghost 3)=γ*x ∧ nodes A (S.ghost 4)=γ*y ∧
    ∀ v : ι→K, mat A v (S.pure a)=
      γ*(radauTap x y*v (S.ghost 3)+radauTap y x*v (S.ghost 4)+(1/9)*v o)
  dirty2 : birth A 1 S.dirty=0
  ghost23 : ∀ j, j=1 ∨ j=2 → birth A j (S.ghost 3)=0 ∧ birth A j (S.ghost 4)=0
  ghostRatio4 : birth A 3 (S.ghost 3)*S.barycentric (S.ghost 4) =
    birth A 3 (S.ghost 4)*S.barycentric (S.ghost 3)
  dirtyOrigin : o≠S.dirty
  dirtyUnweighted : b S.dirty=0
  dirtyColumn : ∃ α β : K, mat A S.dirtyColumn=α • S.dirtyColumn+β • S.barycentric
  ghostColumnAtPure : mat A S.barycentric (S.pure a)=0

namespace LiteralReads

variable {A : Matrix ι ι K} {b g t : ι→K} {o : ι}
  {S : SupportGeometry b g t o} {a : Fin 6} {P : K[X]}
  (H : LiteralReads A b g t o S a P)
include H

omit [CharZero K] in
theorem originAction (v : ι→K) : mat A v o=0 := by
  simp [Matrix.mulVec,dotProduct,H.zeroRow]

omit [CharZero K] in
theorem originBirth (j : ℕ) : birth A j o=0 := by
  change ((j+1:ℕ):K)*mat A ((nodes A)^j) o-(nodes A o)^(j+1)=0
  rw [H.originAction,H.clock,H.originClock,sub_self,zero_pow (Nat.succ_ne_zero j),mul_zero,sub_self]


theorem dirtyAction : mat A S.dirtyColumn∈band o b g t 4 := by
  have d3 : S.dirtyColumn∈band o b g t 3 :=
    dirty_mem H.dirtyOrigin H.dirtyUnweighted S.dirtyG _ S.dirtyColumn_eval
  have d4 := band_mono (by decide : 3≤4) d3
  have h4 := S.barycentric_mem H.ghostOrigin H.ghostUnweighted
  obtain ⟨α,β,e⟩ := H.dirtyColumn
  rw [e]
  exact (band _ _ _ _ _).add_mem ((band _ _ _ _ _).smul_mem α d4)
    ((band _ _ _ _ _).smul_mem β h4)

private theorem row_zero (l : ι→K) (v : ι→K) (support : ∀ i, b i*v i=0) :
    row (b*l) v=0 := by
  rw [row_apply]
  apply Finset.sum_eq_zero
  intro i _
  change (b i*l i)*v i=0
  rw [show (b i*l i)*v i=(b i*v i)*l i by ring,support i,zero_mul]

/-- The only pointwise ghost-column test is at the first pure row.
All other entries needed for grade five follow from the reverse identities. -/
theorem ghostAction : mat A S.barycentric∈band o b g t 5 := by
  let h := S.barycentric
  let h' := mat A h
  have h4 : h∈band o b g t 4 := S.barycentric_mem H.ghostOrigin H.ghostUnweighted
  obtain ⟨_,ho,hw,hg⟩ := mem_band.mp h4
  have hw' (k : ℕ) (ks : k≤4) : read b t k h'=0 := by
    obtain ⟨F,f0,fd,fe⟩ := H.weighted k ks
    obtain ⟨u,w,eq⟩ := native_weightedAdj A b g t k F fd f0 fe
    change read b t k (mat A h)=0
    rw [eq]
    have A0 : (∑ i∈Finset.range (k+2),u i*read b t i h)=0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have := Finset.mem_range.mp hi
      rw [hw i (by omega),mul_zero]
    have B0 : (∑ i∈Finset.range (k-1),w i*read g t i h)=0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have := Finset.mem_range.mp hi
      rw [hg i (by omega),mul_zero]
    rw [A0,B0,zero_add]
  have hs : ∀ i, b i*h i=0 := S.weightedSupport 4 (by decide) h h4
  have hs' : ∀ i, b i*h' i=0 :=
    weighted_five_support b g t o S a h' (H.originAction _) H.ghostColumnAtPure hw'
  refine mem_band.mpr ⟨by omega,H.originAction _,?_,?_⟩
  · intro k _
    exact H.row_zero (t^k) h' hs'
  · intro k hk
    obtain ⟨T,ν,e,Td,_,eq⟩ := H.V k (by omega)
    have castV : ((g-b*nodal t P)*t^k) =
        g*t^k-b*nodal t (P*X^k) := by
      ext i
      simp [nodal]
      ring
    have k0 : row (g*nodal t T) h=0 := by
      rw [polynomial_read g t h T (k+2) (by omega)]
      apply Finset.sum_eq_zero
      intro i hi
      have := Finset.mem_range.mp hi
      rw [hg i (by omega),mul_zero]
    have k1 : row (Pi.single o 1) h=0 := by
      simp [single_dotProduct,ho]
    have last : row (((g-b*nodal t P)*t^k)) h'=0 := by
      change row (((g-b*nodal t P)*t^k)) (mat A h)=0
      rw [transpose_read,eq,row_left_add,row_left_add,row_left_smul,row_left_smul,
        show ∀ u v, row (u-v) h=row u h-row v h by
          intro u v; rw [row_apply,row_apply,row_apply,sub_dotProduct],
        k0,H.row_zero _ _ hs,H.row_zero _ _ hs,k1,mul_zero,mul_zero,sub_zero,add_zero,add_zero]
    rw [castV,show ∀ u v, row (u-v) h'=row u h'-row v h' by
      intro u v; rw [row_apply,row_apply,row_apply,sub_dotProduct],
      H.row_zero _ _ hs',sub_zero] at last
    exact last

/-- The actual vector column hypotheses pay all primitive certificates
and both adjoint caps together; no band membership for any E is assumed. -/
theorem supportInputs
    (pdeg : P.natDegree≤3)
    (pure : ∀ q : K[X], q.natDegree≤10 → quad b t q=integral01 q)
    (ghost : ∀ q : K[X], q.natDegree≤7 → quad g t q=0)
    (scalar : ∀ j<11, ((j+1:ℕ):K)*row b ((nodes A)^j)=1) :
    SupportInputs A b g t o := by
  have wa (k : ℕ) (hk : k≤4) (j : ℕ) (hj : k+j+1≤10) :
      read b t k (birth A j)=0 := by
    obtain ⟨F,f0,fd,fe⟩ := H.weighted k hk
    exact weighted_birth_read A b g t H.clock pure ghost k j hk hj F f0 fd fe
  have small (j : ℕ) (hj : j≤4) : ∀ i, b i*birth A j i=0 := by
    obtain ⟨x,y,γ,xy,xy2,nx,ny,nd,ca,cx,cy,hr⟩ := H.radau
    have co : nodes A o=0 := by rw [H.clock,H.originClock,sub_self]
    have ea := radau_pure_birth A o (S.pure a) (S.ghost 3) (S.ghost 4) γ x y
      xy xy2 nx ny nd co ca cx cy hr j hj
    exact weighted_birth_low A b g t o S a j (H.originBirth j) ea
      (fun k hk => wa k hk j (by omega))
  have weighted (j k : ℕ) (h : k+j+1≤10) : read b t k (birth A j)=0 := by
    by_cases kl : k≤4
    · exact wa k kl j h
    · rw [read_eq_moment]
      apply Finset.sum_eq_zero
      intro i _
      rw [small j (by omega) i,zero_mul]
  have gp (j k : ℕ) (j0 : 0<j) (k2 : k≤2) (h : k+j+1≤7) :
      read g t k (birth A j)=0 := by
    obtain ⟨T,ν,e,d,z,rv⟩ := H.V k k2
    exact ghost_primitive_read A b g t o P pdeg H.clock H.originClock pure ghost
      k j k2 j0 h T d ν e z rv (weighted j)
  refine
    { affine := ⟨1,-1,?_⟩
      origin := fun v _ => H.originAction v
      weightedAdj := ?_
      ghostAdj := ?_
      primitive := all_primitives A b g t o S H.ghostOrigin H.ghostUnweighted
        H.originBirth weighted gp small H.dirty2 H.ghost23 H.ghostRatio4
      scalar := scalar }
  · intro i
    rw [H.clock]
    ring
  · intro k hk
    obtain ⟨F,z,d,f⟩ := H.weighted k hk
    exact native_weightedAdj A b g t k F d z f
  · intro k hk
    obtain ⟨T,ν,e,td,z,ve⟩ := H.V k (by omega)
    have n0 : ν=0 := z (by omega)
    have v' : mat A.transpose ((g-b*nodal t P)*t^k) =
        g*nodal t T-b*nodal t (primitive (P*X^k))+e • Pi.single o 1 := by
      rw [ve,n0,zero_smul,add_zero]
    obtain ⟨F,d,fd,fe⟩ :=
      ghostAdj_of_weightedV A b g t o P pdeg k hk
        (fun i hi => by
          obtain ⟨G,_,gd,ge⟩ := H.weighted i hi
          exact ⟨G,gd,ge⟩) T e td v'
    exact native_ghostAdj A g t o k F d fd fe

/-- All literal scalar/row inputs together conclude exact order eleven
on the native matrix and rooted-tree definitions. The candidate itself
has 13 slots; the lemma uses a finite index type to avoid any index
renaming in a future exact reconstruction. -/
theorem exact_order
    (pdeg : P.natDegree≤3)
    (z s : K) (J : K[X]) (mon : J.Monic) (deg : J.natDegree=7)
    (repr : J=C s*weight*pencil z)
    (non4 : (J4:K[X]).eval z≠0) (non5 : (J5:K[X]).eval z≠0)
    (vanish : ∀ i, b i=0 ∨ J.eval (t i)=0)
    (low : ∀ k<7, quad b t (X^k)=integral01 (X^k))
    (ghost : ∀ q : K[X], q.natDegree≤7 → quad g t q=0) :
    HasOrder 11 A b ∧ ¬HasOrder 12 A b := by
  have pure := eleven_quadratures b t z s J mon deg repr vanish low
  have scalar := native_scalar A b t z s J mon deg repr vanish low H.clock
  exact ⟨S.hasOrder A H.ghostOrigin H.ghostUnweighted H.dirtyAction H.ghostAction
      (H.supportInputs pdeg pure ghost scalar),
    no_native_order_twelve A b t z s J mon deg repr non4 non5 vanish pure H.clock⟩

end LiteralReads
end RKResearch.Certified.Graded.DualMoment11.Jacobi

#print axioms RKResearch.Certified.Graded.DualMoment11.Jacobi.LiteralReads.exact_order
