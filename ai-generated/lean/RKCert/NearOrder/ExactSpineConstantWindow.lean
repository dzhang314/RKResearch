module
public import RKCert.NearOrder.ExactSpineWindow
public import RKCert.ReviewedNative.WeightedFiveWindow

@[expose] public section
namespace RKCert.NearOrder
open RKCert.Paired Module RKResearch.Certified.WeightedFiveWindow
open scoped BigOperators Matrix
variable {R : Type*} [CommRing R] {p : ℕ}

def restrictFive (hp : 5≤p) (u : Vec R p) : Fin 5→R :=
  fun i=>u (Fin.castLE hp i)

theorem restrictFive_row (hp : 5≤p) (u v : Vec R p) (hu : RowThrough u 4) :
    restrictFive hp u ⬝ᵥ restrictFive hp v = row u v := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hp
  rw [row_apply,Fin.sum_univ_add (a:=5) (b:=k)]
  have hz (i : Fin k) : u (Fin.natAdd 5 i)*v (Fin.natAdd 5 i)=0 := by
    rw [hu _ (by change 4<5+i.val; omega),zero_mul]
  simp [dotProduct,restrictFive,hz,Fin.castLE,Fin.castAdd]

/-- At most nineteen fixed effective moments, independent of p.
Only the first five coordinates and the top four grades occur. -/
def HasFiveWindowOrder (A : Fin p→Fin p→R) (b : Vec R p) : Prop :=
  ∀ m j k q : ℕ, 3≤m → m≤5 → m≤p → 1≤k → j≤3 → q≤3 →
    k+j+1+q=m →
    row (tallRow A b p m)
      (diag (fun i=>nodes A i^j) (((mat A : Module.End R (Vec R p))^k) 1)) =
      riseScalar (k:R) j * fallScalar (p:R) q

theorem topSpine_fiveWindow {A : Fin p→Fin p→R} {b : Vec R p}
    (h : HasTopSpineOrder A b p) : HasFiveWindowOrder A b := by
  intro m j k q _ _ hm _ hj hq hg
  simpa only [pow_zero,Module.End.one_eq_id,LinearMap.id_apply] using
    tallMoment_target h m 0 j k q hm hj hq (by omega)

/-- Only the sixteen effective readings actually used by the proof.
Three of the readings are repeated chain conditions in different windows. -/
def HasSparseFiveWindowOrder (A : Fin p→Fin p→R) (b : Vec R p) : Prop :=
  ∀ m j k q : ℕ, 3≤m → m≤5 → m≤p →
    (k=1 ∨ k=2 ∨ (m=4 ∧ k=3)) → j≤3 → q≤3 →
    k+j+1+q=m →
    row (tallRow A b p m)
      (diag (fun i=>nodes A i^j) (((mat A : Module.End R (Vec R p))^k) 1)) =
      riseScalar (k:R) j * fallScalar (p:R) q

theorem fiveWindow_sparse {A : Fin p→Fin p→R} {b : Vec R p}
    (h : HasFiveWindowOrder A b) : HasSparseFiveWindowOrder A b := by
  intro m j k q h3 h5 hm hk hj hq hg
  exact h m j k q h3 h5 hm (by omega) hj hq hg

theorem sparseFiveWindow_impossible [Nontrivial R]
    {A : Fin p→Fin p→R} {b : Vec R p} (ha : StrictLower A)
    (h : HasSparseFiveWindowOrder A b) (hp : 5≤p) : False := by
  let M : Module.End R (Vec R p) := mat A
  let B := tallRow A b p 5
  let D := tallRow A b p 4
  let N := tallRow A b p 3
  let c := nodes A
  let v := (M^2) 1
  have hB : RowThrough B 4 := tallRow_through ha b 5 (by omega) hp
  have hD : RowThrough D 3 := tallRow_through ha b 4 (by omega) (by omega)
  have hN : RowThrough N 2 := tallRow_through ha b 3 (by omega) (by omega)
  have hD' : RowThrough D 4 := fun i hi=>hD i (by omega)
  have hN' : RowThrough N 4 := fun i hi=>hN i (by omega)
  have hM1 : M 1=c := by
    ext i
    simp [M,mat_apply,c,nodes]
  have hpow (m j k q : ℕ) (hm : m≤p) (h3 : 3≤m) (h5 : m≤5) (hk : k=1 ∨ k=2 ∨ (m=4 ∧ k=3)) (hj : j≤3) (hq : q≤3)
      (hgrade : k+j+0+1+q=m) :
      row (tallRow A b p m) (diag (fun i=>c i^j) ((M^k) 1)) =
      riseScalar (k:R) j * fallScalar (p:R) q := by
    exact h m j k q h3 h5 hm hk hj hq (by omega)
  have hC (m j q : ℕ) (hm : m≤p) (h3:3≤m) (h5:m≤5) (hj:j≤3) (hq:q≤3) (hg:1+j+0+1+q=m) :
      row (tallRow A b p m) (fun i=>c i^j*c i)=
      riseScalar (1:R) j * fallScalar (p:R) q := by
    have he := hpow m j 1 q hm h3 h5 (Or.inl rfl) hj hq hg
    rw [pow_one,hM1,show diag (fun i=>c i^j) c=(fun i=>c i^j*c i) by ext i; rfl] at he
    simpa only [Nat.cast_one] using he
  have hV (m j q : ℕ) (hm : m≤p) (h3:3≤m) (h5:m≤5) (hj:j≤3) (hq:q≤3) (hg:2+j+0+1+q=m) :
      row (tallRow A b p m) (fun i=>c i^j*v i)=
      riseScalar (2:R) j * fallScalar (p:R) q := by
    have he := hpow m j 2 q hm h3 h5 (Or.inr (Or.inl rfl)) hj hq hg
    change row (tallRow A b p m) (diag (fun i=>c i^j) v)=_ at he
    rw [show diag (fun i=>c i^j) v=(fun i=>c i^j*v i) by ext i; rfl] at he
    exact he
  have hrC (m j q : ℕ) (hr : RowThrough (tallRow A b p m) 4)
      (hm:m≤p) (h3:3≤m) (h5:m≤5) (hj:j≤3) (hq:q≤3) (hg:1+j+0+1+q=m) :
      restrictFive hp (tallRow A b p m) ⬝ᵥ
        (fun i=>((restrictFive hp c) i)^j*(restrictFive hp c) i) =
        riseScalar (1:R) j * fallScalar (p:R) q := by
    rw [show (fun i : Fin 5=>((restrictFive hp c) i)^j*(restrictFive hp c) i)=
      restrictFive hp (fun i=>c i^j*c i) by rfl,restrictFive_row hp _ _ hr]
    exact hC m j q hm h3 h5 hj hq hg
  have hrV (m j q : ℕ) (hr : RowThrough (tallRow A b p m) 4)
      (hm:m≤p) (h3:3≤m) (h5:m≤5) (hj:j≤3) (hq:q≤3) (hg:2+j+0+1+q=m) :
      restrictFive hp (tallRow A b p m) ⬝ᵥ
        (fun i=>((restrictFive hp c) i)^j*(restrictFive hp v) i) =
        riseScalar (2:R) j * fallScalar (p:R) q := by
    rw [show (fun i : Fin 5=>((restrictFive hp c) i)^j*(restrictFive hp v) i)=
      restrictFive hp (fun i=>c i^j*v i) by rfl,restrictFive_row hp _ _ hr]
    exact hV m j q hm h3 h5 hj hq hg
  have hMom : Moments (p:R) (restrictFive hp B) (restrictFive hp D)
      (restrictFive hp N) (restrictFive hp c) (restrictFive hp v) := by
    constructor
    · convert hrC 5 0 3 hB hp (by decide) (by decide) (by decide) (by decide) (by decide) using 1 <;> simp [B,riseScalar,fallScalar,pow_succ,Pi.mul_apply] <;> (try simp [dotProduct,Pi.pow_apply,Pi.mul_apply]) <;> ring
    · convert hrC 5 1 2 hB hp (by decide) (by decide) (by decide) (by decide) (by decide) using 1 <;> simp [B,riseScalar,fallScalar,pow_succ,Pi.mul_apply] <;> (try simp [dotProduct,Pi.pow_apply,Pi.mul_apply]) <;> ring
    · convert hrC 5 2 1 hB hp (by decide) (by decide) (by decide) (by decide) (by decide) using 1 <;> simp [B,riseScalar,fallScalar,pow_two,Pi.mul_apply,pow_succ,Pi.mul_apply] <;> (try simp [dotProduct,Pi.pow_apply,Pi.mul_apply]) <;> ring
    · convert hrC 5 3 0 hB hp (by decide) (by decide) (by decide) (by decide) (by decide) using 1 <;> simp [B,riseScalar,fallScalar,pow_succ,Pi.mul_apply,pow_succ,Pi.mul_apply] <;> (try simp [dotProduct,Pi.pow_apply,Pi.mul_apply]) <;> ring
    · convert hrV 5 0 2 hB hp (by decide) (by decide) (by decide) (by decide) (by decide) using 1 <;> simp [B,riseScalar,fallScalar,pow_succ,Pi.mul_apply] <;> (try simp [dotProduct,Pi.pow_apply,Pi.mul_apply]) <;> ring
    · convert hrV 5 1 1 hB hp (by decide) (by decide) (by decide) (by decide) (by decide) using 1 <;> simp [B,riseScalar,fallScalar,pow_succ,Pi.mul_apply] <;> (try simp [dotProduct,Pi.pow_apply,Pi.mul_apply]) <;> ring
    · convert hrV 5 2 0 hB hp (by decide) (by decide) (by decide) (by decide) (by decide) using 1 <;> simp [B,riseScalar,fallScalar,pow_two,Pi.mul_apply,pow_succ,Pi.mul_apply] <;> (try simp [dotProduct,Pi.pow_apply,Pi.mul_apply]) <;> ring
    · convert hrC 4 0 2 hD' (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) using 1 <;> simp [D,riseScalar,fallScalar,pow_succ,Pi.mul_apply] <;> (try simp [dotProduct,Pi.pow_apply,Pi.mul_apply]) <;> ring
    · convert hrC 4 1 1 hD' (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) using 1 <;> simp [D,riseScalar,fallScalar,pow_succ,Pi.mul_apply] <;> (try simp [dotProduct,Pi.pow_apply,Pi.mul_apply]) <;> ring
    · convert hrC 4 2 0 hD' (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) using 1 <;> simp [D,riseScalar,fallScalar,pow_two,Pi.mul_apply,pow_succ,Pi.mul_apply] <;> (try simp [dotProduct,Pi.pow_apply,Pi.mul_apply]) <;> ring
    · convert hrV 4 0 1 hD' (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) using 1 <;> simp [D,riseScalar,fallScalar,pow_succ,Pi.mul_apply] <;> (try simp [dotProduct,Pi.pow_apply,Pi.mul_apply]) <;> ring
    · convert hrV 4 1 0 hD' (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) using 1 <;> simp [D,riseScalar,fallScalar,pow_succ,Pi.mul_apply] <;> (try simp [dotProduct,Pi.pow_apply,Pi.mul_apply]) <;> ring
    · convert hrC 3 0 1 hN' (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) using 1 <;> simp [N,riseScalar,fallScalar,pow_succ,Pi.mul_apply] <;> (try simp [dotProduct,Pi.pow_apply,Pi.mul_apply]) <;> ring
    · convert hrC 3 1 0 hN' (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) using 1 <;> simp [N,riseScalar,fallScalar,pow_succ,Pi.mul_apply] <;> (try simp [dotProduct,Pi.pow_apply,Pi.mul_apply]) <;> ring
    · convert hrV 3 0 0 hN' (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) using 1 <;> simp [N,riseScalar,fallScalar,pow_succ,Pi.mul_apply] <;> (try simp [dotProduct,Pi.pow_apply,Pi.mul_apply]) <;> ring
  have hNv : row N v=1 := by
    simpa [N,v,diag_power_zero,riseScalar,fallScalar] using
      hpow 3 0 2 0 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hfac : IsUnit (p.factorial:R) := by
    have hh := hNv
    change row (tallRow A b p 3) v=1 at hh
    rw [tallRow_pair] at hh
    exact IsUnit.of_mul_eq_one _ hh
  have hP : IsUnit (p:R) := natUnitOfFactorial hfac (by omega) le_rfl
  have hP3 : IsUnit ((p:R)-3) := by
    rw [←Nat.cast_ofNat,←Nat.cast_sub (by omega : 3≤p)]
    exact natUnitOfFactorial hfac (by omega) (by omega)
  have hP4 : IsUnit ((p:R)-4) := by
    rw [←Nat.cast_ofNat,←Nat.cast_sub (by omega : 4≤p)]
    exact natUnitOfFactorial hfac (by omega) (by omega)
  have h2 : IsUnit (2:R) := by
    exact natUnitOfFactorial (n:=2) hfac (by omega) (by omega)
  have hcFrom : ColumnFrom c 1 := by
    rw [←hM1]
    simpa only [M,pow_one,Nat.zero_add] using
      mat_pow_from (v:=(1:Vec R p)) (k:=0) ha (by intro i hi;omega) 1
  have hNv' : row N (M c)=1 := by
    simpa only [v,pow_two,Module.End.mul_eq_comp,LinearMap.comp_apply,hM1] using hNv
  have hf := localPair_factor (u:=N) (v:=c) (i:=⟨2,by omega⟩) (j:=⟨1,by omega⟩)
        ha hN hcFrom (by change 1≤2; decide)
  change row N (M c)=_ at hf
  rw [hNv'] at hf
  have hx : IsUnit ((restrictFive hp c) 1) := by
    change IsUnit (c (Fin.castLE hp (1:Fin 5)))
    rw [show Fin.castLE hp (1:Fin 5)=⟨1,by omega⟩ from Fin.ext rfl]
    have hh : N ⟨2,by omega⟩ * path A 1 1 * c ⟨1,by omega⟩=1 := hf.symm
    exact isUnit_of_mul_isUnit_right (hh.symm ▸ isUnit_one)
  have he : ColumnFrom ((M^3) 1) 3 := by
    simpa only [M,Nat.zero_add] using mat_pow_from (v:=(1:Vec R p)) (k:=0) ha (by intro i hi;omega) 3
  have hread : row D ((M^3) 1)=1 := by
    simpa [D,diag_power_zero,riseScalar,fallScalar] using hpow 4 0 3 0 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hD3 : IsUnit ((restrictFive hp D) 3) := by
    rw [row_at_single (i:=⟨3,by omega⟩) hD he] at hread
    exact IsUnit.of_mul_eq_one _ hread
  have hc0 : (restrictFive hp c) 0=0 := by
    simp only [restrictFive,c,nodes]
    apply Finset.sum_eq_zero
    intro i hi
    apply ha
    simp
  have hv : ColumnFrom v 2 := by
    simpa only [v,M,Nat.zero_add] using mat_pow_from (v:=(1:Vec R p)) (k:=0) ha (by intro i hi;omega) 2
  exact impossible hMom hc0 (hv _ (by change 0<2; decide)) (hv _ (by change 1<2; decide))
    (hD _ (by change 3<4; decide)) (hN _ (by change 2<3; decide)) (hN _ (by change 2<4; decide))
    hP hP3 hP4 h2 hx hD3

theorem fiveWindow_impossible [Nontrivial R]
    {A : Fin p→Fin p→R} {b : Vec R p} (ha : StrictLower A)
    (h : HasFiveWindowOrder A b) (hp : 5≤p) : False :=
  sparseFiveWindow_impossible ha (fiveWindow_sparse h) hp

theorem exactTopSpine_impossible_five_window [Nontrivial R]
    {A : Fin p→Fin p→R} {b : Vec R p} (ha : StrictLower A)
    (h : HasTopSpineOrder A b p) (hp : 5≤p) : False :=
  fiveWindow_impossible ha (topSpine_fiveWindow h) hp

end RKCert.NearOrder
