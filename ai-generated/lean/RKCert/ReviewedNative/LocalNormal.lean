module
public import RKCert.ReviewedNative.CoverGrid
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.FieldTheory.Minpoly.Field

@[expose] public section
namespace RKResearch.Certified.LocalNormal
open scoped BigOperators Polynomial Classical
open Polynomial
noncomputable section
variable {K S : Type*} [Field K] [CommRing S]
variable {ι : Type*} [Fintype ι] {N : ℕ}

/-- Normal-form coefficient indexed by total ideal degree and exponents
in the auxiliary nilpotent generators. -/
def grade (a : ι→Fin N) : ℕ := ∑ i,(a i).val

def Normal (M : K[X]) (c : Fin N→(ι→Fin N)→K[X]) : Prop :=
  (∀ n a,(c n a).degree<M.degree) ∧
    (∀ n a,n.val<grade a→c n a=0)

def render (M : K[X]) (φ : K[X]→+*S) (y : ι→S)
    (c : Fin N→(ι→Fin N)→K[X]) : S :=
  ∑ n,∑ a,φ (c n a)*φ M^(n.val-grade a)*∏ i,y i^(a i).val

theorem normal_zero (M : K[X]) (hM : M.Monic) :
    Normal (ι:=ι) (N:=N) M 0 := by
  refine ⟨?_,by simp⟩
  intro n a
  simpa using (bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr hM.ne_zero) : ⊥<M.degree)

theorem normal_add (M : K[X]) (c d : Fin N→(ι→Fin N)→K[X])
    (hc : Normal M c) (hd : Normal M d) : Normal M (c+d) := by
  refine ⟨fun n a=> (degree_add_le (c n a) (d n a)).trans_lt (max_lt (hc.1 n a) (hd.1 n a)),?_⟩
  intro n a h
  simp [hc.2 n a h,hd.2 n a h]

theorem normal_sum (M : K[X]) (hM : M.Monic) {α : Type*} (s : Finset α)
    (c : α→Fin N→(ι→Fin N)→K[X]) (hc : ∀ i∈s,Normal M (c i)) :
    Normal M (∑ i∈s,c i) := by
  induction s using Finset.induction_on with
  | empty => simpa using normal_zero (ι:=ι) (N:=N) M hM
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact normal_add M _ _ (hc i (Finset.mem_insert_self _ _)) (ih fun j hj=>hc j (Finset.mem_insert_of_mem hj))

theorem render_zero (M : K[X]) (φ : K[X]→+*S) (y : ι→S) :
    render M φ y (0 : Fin N→(ι→Fin N)→K[X])=0 := by simp [render]

theorem render_add (M : K[X]) (φ : K[X]→+*S) (y : ι→S)
    (c d : Fin N→(ι→Fin N)→K[X]) :
    render M φ y (c+d)=render M φ y c+render M φ y d := by
  simp [render,add_mul,Finset.sum_add_distrib]

theorem render_sum (M : K[X]) (φ : K[X]→+*S) (y : ι→S) {α : Type*} (s : Finset α)
    (c : α→Fin N→(ι→Fin N)→K[X]) :
    render M φ y (∑ i∈s,c i)=∑ i∈s,render M φ y (c i) := by
  induction s using Finset.induction_on with
  | empty => simp [render_zero]
  | insert i s hi ih => simp [Finset.sum_insert hi,render_add,ih]

def singleton (n : Fin N) (a : ι→Fin N) (f : K[X]) :
    Fin N→(ι→Fin N)→K[X] :=
  fun j b=>if j=n then if b=a then f else 0 else 0

theorem normal_singleton (M : K[X]) (hM : M.Monic) (n : Fin N) (a : ι→Fin N)
    (h : grade a≤n.val) (f : K[X]) (hf : f.degree<M.degree) :
    Normal M (singleton n a f) := by
  have hz := (normal_zero (ι:=ι) (N:=N) M hM).1 n a
  constructor
  · intro j b
    by_cases hj : j=n <;> by_cases hb : b=a <;> simp [singleton,hj,hb,hf] <;> exact hz
  · intro j b hjb
    by_cases hj : j=n
    · subst j
      by_cases hb : b=a
      · subst b; omega
      · simp [singleton,hb]
    · simp [singleton,hj]

theorem render_singleton (M : K[X]) (φ : K[X]→+*S) (y : ι→S) (n : Fin N)
    (a : ι→Fin N) (f : K[X]) :
    render M φ y (singleton n a f)=φ f*φ M^(n.val-grade a)*∏ i,y i^(a i).val := by
  simp [render,singleton,apply_ite,map_zero,ite_mul,Finset.sum_ite_eq']

/-- Every monomial admits a bounded normal form under a joint nilpotence
assumption. This is valid for a product target, so a single coefficient
array works simultaneously for the reference and every grid evaluation. -/
theorem exists_normal_monomial (M : K[X]) (hM : M.Monic)
    (φ : K[X]→+*S) (y : ι→S)
    (hnil : ∀ (j : ℕ) (d : ι→ℕ), N≤j+∑ i,d i→φ M^j*∏ i,y i^(d i)=0)
    (f : K[X]) (d : ι→ℕ) :
    ∃ c : Fin N→(ι→Fin N)→K[X],Normal M c ∧ render M φ y c=φ f*∏ i,y i^(d i) := by
  let g := ∑ i,d i
  by_cases hg : N≤g
  · refine ⟨0,normal_zero M hM,?_⟩
    have hz := hnil 0 d (by simpa [g] using hg)
    rw [render_zero]
    simpa using (mul_eq_zero_of_right (φ f) (by simpa using hz)).symm
  have hlt : g<N := by omega
  let a : ι→Fin N := fun i=>⟨d i,(Finset.single_le_sum (f:=d) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)).trans_lt hlt⟩
  have ha : grade a=g := rfl
  obtain ⟨q,c,hc,hf⟩ := CoverGrid.exists_madic_expansion M f hM (N-g)
  let n (j : Fin (N-g)) : Fin N := ⟨j.val+g,by have := j.isLt; omega⟩
  let z (j : Fin (N-g)) := singleton (n j) a (c j)
  refine ⟨∑ j,z j,normal_sum M hM _ z (fun j _=>normal_singleton M hM _ _ (by rw [ha]; dsimp [n]; omega) _ (hc j)),?_⟩
  rw [render_sum]
  simp only [z,render_singleton,ha,n,Nat.add_sub_cancel]
  have hz := hnil (N-g) d (by change N≤N-g+g; omega)
  conv_rhs => rw [hf]
  simp only [map_add,map_mul,map_pow,map_sum,add_mul,Finset.sum_mul]
  have hzero : φ M^(N-g)*φ q*(∏ i,y i^(d i))=0 := by
    rw [mul_comm (φ M^(N-g)) (φ q),mul_assoc,hz,mul_zero]
  rw [hzero,zero_add]
  apply Finset.sum_congr rfl
  intro j _
  change φ (c j)*φ M^j.val*(∏ i,y i^(d i))=φ M^j.val*φ (c j)*(∏ i,y i^(d i))
  rw [mul_comm (φ (c j))]

theorem exists_normal (M : K[X]) (hM : M.Monic)
    (φ : K[X]→+*S) (y : ι→S)
    (hnil : ∀ (j : ℕ) (d : ι→ℕ), N≤j+∑ i,d i→φ M^j*∏ i,y i^(d i)=0)
    (p : MvPolynomial ι K[X]) :
    ∃ c : Fin N→(ι→Fin N)→K[X],Normal M c ∧ render M φ y c=MvPolynomial.eval₂Hom φ y p := by
  classical
  rw [p.as_sum,map_sum]
  choose c hc hr using fun d : ι→₀ ℕ=>exists_normal_monomial M hM φ y hnil (p.coeff d) d
  refine ⟨∑ d∈p.support,c d,normal_sum M hM p.support c (fun d _=>hc d),?_⟩
  rw [render_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [hr,MvPolynomial.eval₂Hom_monomial,Finsupp.prod_fintype]
  intro i
  simp


/-- Evaluating a normal form on a curve y_i=M x_i gives its total-grade
coefficient expansion. -/
theorem render_curve (M : K[X]) (φ : K[X]→+*S) (x : ι→K[X])
    (c : Fin N→(ι→Fin N)→K[X]) (hc : Normal M c) :
    render M φ (fun i=>φ (M*x i)) c =
      φ (∑ n : Fin N,M^n.val*(∑ a,c n a*∏ i,x i^(a i).val)) := by
  simp only [render,map_sum,map_mul,map_pow,map_prod,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : n.val<grade a
  · simp [hc.2 n a h]
  · simp only [mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
    rw [show (∑ i,(a i).val)=grade a by rfl]
    rw [show φ (c n a)*φ M^(n.val-grade a)*(φ M^grade a * ∏ i,φ (x i)^(a i).val)=
        φ M^(n.val-grade a)*φ M^grade a * (φ (c n a)*∏ i,φ (x i)^(a i).val) by ac_rfl]
    rw [←pow_add,Nat.sub_add_cancel (Nat.le_of_not_gt h)]

section Cover
variable {B L : Type*} [CommRing B] [Algebra K B] [Field L]

abbrev Curve (M : K[X]) (N : ℕ) := K[X] ⧸ Ideal.span {M^N}

def curveEval (M : K[X]) (x : Fin N→K[X]) :
    MvPolynomial ι K[X]→ₐ[K] ((ι→Fin N)→Curve M N) :=
  AlgHom.pi fun z=>MvPolynomial.aevalTower (Ideal.Quotient.mkₐ K (Ideal.span {M^N}))
    (fun i=>Ideal.Quotient.mk (Ideal.span {M^N}) (M*x (z i)))

theorem curve_nilpotent (M : K[X]) (x : ι→K[X]) (j : ℕ) (d : ι→ℕ)
    (h : N≤j+∑ i,d i) :
    (Ideal.Quotient.mk (Ideal.span {M^N}) M)^j *
      ∏ i,(Ideal.Quotient.mk (Ideal.span {M^N}) (M*x i))^(d i)=0 := by
  simp only [←map_pow,←map_prod,←map_mul,mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  rw [←mul_assoc,←pow_add,Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_span_singleton.mpr ((pow_dvd_pow M h).trans (dvd_mul_right _ _))

/-- The kernel of all curve evaluations is contained in the kernel
of the reference evaluation whenever its chosen generators satisfy
the same joint nilpotence. -/
theorem curve_kernel_le (M : K[X]) (hM : M.Monic)
    (ρ : K[X]→+*L) (hρ : ρ M=0) (hfaith : ∀ f,ρ f=0→M∣f)
    (x : Fin N→K[X]) (hx : Function.Injective (ρ∘x))
    (e : K[X]→ₐ[K] B) (y : ι→B)
    (hnil : ∀ (j : ℕ) (d : ι→ℕ), N≤j+∑ i,d i→e M^j*∏ i,y i^(d i)=0) :
    RingHom.ker (curveEval (ι:=ι) M x).toRingHom ≤ RingHom.ker (MvPolynomial.aevalTower e y).toRingHom := by
  classical
  let Q := Curve M N
  let mk : K[X]→+*Q := Ideal.Quotient.mk _
  let φ : K[X]→+* (B × ((ι→Fin N)→Q)) := e.toRingHom.prod (RingHom.pi fun _=>mk)
  let Y : ι→(B × ((ι→Fin N)→Q)) := fun i=>(y i,fun z=>mk (M*x (z i)))
  have hN : ∀ (j : ℕ) (d : ι→ℕ), N≤j+∑ i,d i→φ M^j*∏ i,Y i^(d i)=0 := by
    intro j d h
    apply Prod.ext
    · change e M^j* (∏ i,Y i^(d i)).1 = 0
      rw [show (∏ i,Y i^(d i)).1=∏ i,y i^(d i) from (map_prod (RingHom.fst _ _) _ _)]
      exact hnil j d h
    · funext z
      let π := (Pi.evalRingHom (fun _ : ι→Fin N=>Q) z).comp (RingHom.snd B _)
      change π (φ M^j*∏ i,Y i^(d i))=0
      simp only [map_mul,map_pow,map_prod]
      exact curve_nilpotent M (fun i=>x (z i)) j d h
  intro p hp
  obtain ⟨c,hc,hcval⟩:=exists_normal M hM φ Y hN p
  have hg (z : ι→Fin N) :
      render M mk (fun i=>mk (M*x (z i))) c=curveEval M x p z := by
    let π := (Pi.evalRingHom (fun _ : ι→Fin N=>Q) z).comp (RingHom.snd B _)
    have hh:=congrArg π hcval
    rw [MvPolynomial.map_eval₂Hom] at hh
    simp only [render,map_sum,map_mul,map_pow,map_prod] at hh
    exact hh
  have hz (z : ι→Fin N) : M^N∣
      ∑ n : Fin N,M^n.val*(∑ a,c n a*∏ i,x (z i)^(a i).val) := by
    have h:=hg z
    rw [render_curve M mk _ c hc] at h
    have hpz : curveEval M x p z=0 := congrFun (RingHom.mem_ker.mp hp) z
    rw [hpz] at h
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hzero := CoverGrid.graded_grid_injective ρ M hM.ne_zero hρ x hx N c
    (fun n a h=>CoverGrid.remainder_ne_zero_of_dvd M (c n a) hM (hc.1 n a) (hfaith _ h)) hz
  rw [hzero,render_zero] at hcval
  have hh:=congrArg (RingHom.fst B ((ι→Fin N)→Q)) hcval
  rw [MvPolynomial.map_eval₂Hom] at hh
  exact RingHom.mem_ker.mpr hh.symm

/-- A surjective reference evaluation with jointly nilpotent generators
is a quotient of the subalgebra traced out by the finite curve grid. -/
theorem exists_local_cover (M : K[X]) (hM : M.Monic)
    (ρ : K[X]→+*L) (hρ : ρ M=0) (hfaith : ∀ f,ρ f=0→M∣f)
    (x : Fin N→K[X]) (hx : Function.Injective (ρ∘x))
    (e : K[X]→ₐ[K] B) (y : ι→B)
    (hnil : ∀ (j : ℕ) (d : ι→ℕ), N≤j+∑ i,d i→e M^j*∏ i,y i^(d i)=0)
    (hs : Function.Surjective (MvPolynomial.aevalTower e y)) :
    ∃ U : Subalgebra K ((ι→Fin N)→Curve M N),∃ f : U→ₐ[K] B, Function.Surjective f := by
  let g := curveEval (ι:=ι) M x
  let a := MvPolynomial.aevalTower e y
  have hker := curve_kernel_le M hM ρ hρ hfaith x hx e y hnil
  let l := Ideal.Quotient.liftₐ (RingHom.ker g.toRingHom) a (fun p hp=>RingHom.mem_ker.mp (hker hp))
  let q := Ideal.quotientKerEquivRange g
  refine ⟨g.range,l.comp q.symm.toAlgHom,?_⟩
  have hl : Function.Surjective l := by
    intro b
    obtain ⟨p,hp⟩:=hs b
    exact ⟨Ideal.Quotient.mk _ p,hp⟩
  exact hl.comp q.symm.surjective

end Cover


section Local
variable {B : Type*} [CommRing B] [Algebra K B] [FiniteDimensional K B]

/-- A finite algebra with a nilpotent maximal ideal and simple residue
field embeds, up to quotient, in a product of monogenic finite algebras.
The quotient generator is given by a lift z in the original algebra. -/
theorem exists_cover_of_nilpotent_maximal [Infinite K]
    (J : Ideal B) [J.IsMaximal] (N : ℕ) (hJ : J^N=⊥) (z : B)
    (hz : Function.Surjective (Polynomial.aeval ((Ideal.Quotient.mk J) z) :
      K[X]→ₐ[K] (B ⧸ J))) :
    ∃ M : K[X],M.Monic ∧ ∃ U : Subalgebra K
      ((Fin (Module.finrank K B)→Fin N)→Curve M N),
      ∃ f : U→ₐ[K] B,Function.Surjective f := by
  classical
  letI : Field (B ⧸ J) := Ideal.Quotient.field J
  let res := Ideal.Quotient.mkₐ K J
  let e : K[X]→ₐ[K] B := Polynomial.aeval z
  let ρ : K[X]→ₐ[K] (B ⧸ J) := Polynomial.aeval (res z)
  have hρe (f : K[X]) : ρ f=res (e f) := Polynomial.aeval_algHom_apply res z f
  letI : FiniteDimensional K (B ⧸ J) :=
    FiniteDimensional.of_surjective res.toLinearMap (Ideal.Quotient.mkₐ_surjective K J)
  let M := minpoly K (res z)
  have hM : M.Monic := minpoly.monic (IsIntegral.of_finite K (res z))
  have hρ : ρ M=0 := minpoly.aeval K (res z)
  have hfaith (f : K[X]) (hf : ρ f=0) : M∣f := minpoly.dvd K (res z) hf
  let b := Module.finBasis K B
  choose f hf using fun i=>hz (res (b i))
  let y (i : Fin (Module.finrank K B)) := b i-e (f i)
  have hy (i : Fin (Module.finrank K B)) : y i∈J := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change res (b i-e (f i))=0
    rw [map_sub,←hρe,show ρ (f i)=res (b i) from hf i,sub_self]
  have hMe : e M∈J := Ideal.Quotient.eq_zero_iff_mem.mp (by
    change res (e M)=0
    rw [←hρe,hρ])
  have hnil (j : ℕ) (d : Fin (Module.finrank K B)→ℕ) (h : N≤j+∑ i,d i) :
      e M^j*∏ i,y i^(d i)=0 := by
    have hprod : (∏ i,y i^(d i))∈J^(∑ i,d i) := by
      rw [←Finset.prod_pow_eq_pow_sum]
      exact Ideal.prod_mem_prod fun i _=>Ideal.pow_mem_pow (hy i) _
    have hmem := Ideal.mul_mem_mul (Ideal.pow_mem_pow hMe j) hprod
    rw [←pow_add] at hmem
    exact Ideal.mem_bot.mp (hJ ▸ Ideal.pow_le_pow_right h hmem)
  have hs : Function.Surjective (MvPolynomial.aevalTower e y) := by
    intro v
    refine ⟨∑ i, MvPolynomial.C (Polynomial.C (b.repr v i)) *
      (MvPolynomial.X i+MvPolynomial.C (f i)),?_⟩
    simp only [map_sum,map_mul,map_add,MvPolynomial.aevalTower_C,MvPolynomial.aevalTower_X]
    have heC (a : K) : e (Polynomial.C a)=algebraMap K B a := by simp [e]
    simp only [heC,y,sub_add_cancel,←Algebra.smul_def]
    exact b.sum_repr v
  let w := Infinite.natEmbedding K
  let x (i : Fin N) : K[X] := Polynomial.C (w i.val)
  have hx : Function.Injective (ρ.toRingHom∘x) := by
    intro i j hij
    apply Fin.ext
    apply w.injective
    apply (algebraMap K (B ⧸ J)).injective
    simpa [ρ,x,Polynomial.aeval_C] using hij
  obtain ⟨U,g,hg⟩ := exists_local_cover M hM ρ.toRingHom hρ hfaith x hx e y hnil hs
  exact ⟨M,hM,U,g,hg⟩

end Local

end
end RKResearch.Certified.LocalNormal
