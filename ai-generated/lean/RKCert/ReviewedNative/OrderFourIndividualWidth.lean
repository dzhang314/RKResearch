module
public import RKCert.ReviewedNative.OrderThreePrefixRing

@[expose] public section
namespace RKResearch.Certified.OrderFourIndividualWidth
open RKResearch FiniteRootedTree PrefixRowModule OrderThreePrefixRing
open scoped Matrix FiniteRootedTree BigOperators Classical
noncomputable section
variable {R : Type*} [CommRing R]

/-- Eight elementary weights through cutoff four, in the order
leaf, clock, clock squared, chain three, clock cubed, mixed,
extension of bush three, chain four. -/
def tD : FiniteRootedTree := tB ◂ .leaf
def tE : FiniteRootedTree := t2 ◂ t2
def tF : FiniteRootedTree := .leaf ◂ tB
def tG : FiniteRootedTree := .leaf ◂ tC

def read4 (f : Prefix R 4) : Fin 8 → R :=
  ![f ⟨t1,by decide⟩,f ⟨t2,by decide⟩,f ⟨tB,by decide⟩,f ⟨tC,by decide⟩,
    f ⟨tD,by decide⟩,f ⟨tE,by decide⟩,f ⟨tF,by decide⟩,f ⟨tG,by decide⟩]

def tE' : FiniteRootedTree := tC ◂ .leaf

theorem order_four (t : FiniteRootedTree) (h : t.order.val≤4) :
    t=t1 ∨ t=t2 ∨ t=tB ∨ t=tC ∨ t=tD ∨ t=tE ∨ t=tF ∨ t=tG ∨ t=tE' := by
  cases t with
  | leaf => exact Or.inl rfl
  | butcherProduct t u =>
    have ht := t.order.pos
    have hu := u.order.pos
    simp only [order,PNat.add_coe] at h
    rcases order_three t (by omega) with rfl|rfl|rfl|rfl <;>
      rcases order_three u (by omega) with rfl|rfl|rfl|rfl <;>
      first | (simp [t1,t2,tB,tC,tD,tE,tF,tG,tE']; done) |
        (simp [t2,tB,tC,order,PNat.add_coe] at h)

theorem duplicate_weight {s : Nat} (A : Matrix (Fin s) (Fin s) R)
    (b : Fin s→R) :
    outputPrefix A b 4 ⟨tE',by decide⟩ =
    outputPrefix A b 4 ⟨tE,by decide⟩ := by
  simp [outputPrefix,tE',tE,tC,t2,Φ,mul_comm]

theorem output_read4_injective {s r : Nat}
    (A : Matrix (Fin s) (Fin s) R) (b : Fin s→R)
    (D : Matrix (Fin r) (Fin r) R) (d : Fin r→R)
    (h : read4 (outputPrefix A b 4)=read4 (outputPrefix D d 4)) :
    outputPrefix A b 4=outputPrefix D d 4 := by
  funext t
  rcases order_four t.val t.property with h1|h2|hB|hC|hD|hE|hF|hG|hE'
  · rw [show t=⟨t1,by decide⟩ from Subtype.ext h1]; exact congrFun h 0
  · rw [show t=⟨t2,by decide⟩ from Subtype.ext h2]; exact congrFun h 1
  · rw [show t=⟨tB,by decide⟩ from Subtype.ext hB]; exact congrFun h 2
  · rw [show t=⟨tC,by decide⟩ from Subtype.ext hC]; exact congrFun h 3
  · rw [show t=⟨tD,by decide⟩ from Subtype.ext hD]; exact congrFun h 4
  · rw [show t=⟨tE,by decide⟩ from Subtype.ext hE]; exact congrFun h 5
  · rw [show t=⟨tF,by decide⟩ from Subtype.ext hF]; exact congrFun h 6
  · rw [show t=⟨tG,by decide⟩ from Subtype.ext hG]; exact congrFun h 7
  · rw [show t=⟨tE',by decide⟩ from Subtype.ext hE',duplicate_weight,duplicate_weight]
    exact congrFun h 5

variable {K : Type*} [Field K]

/-- Scalar parameterization: x,y,z,w are stage clocks, k,m,n
are the last three entries of Ac. The last stage reads the
third and fourth stages with coefficients e and f. -/
def stages (x y z w k m n e f : K) : Matrix (Fin 5) (Fin 5) K :=
  !![0,0,0,0,0;
     x,0,0,0,0;
     y-k/x,k/x,0,0,0;
     z-m/x,m/x,0,0,0;
     w-(n-y*e-z*f)/x-e-f,(n-y*e-z*f)/x,e,f,0]

theorem stages_read (x y z w k m n e f a b c d T : K) (hx : x ≠ 0) :
    let A := stages x y z w k m n e f
    let B : Fin 5 → K := ![T-a-b-c-d,a,b,c,d]
    (∀ i j,i≤j→A i j=0) ∧
      read4 (outputPrefix A B 4) =
      ![T,a*x+b*y+c*z+d*w,a*x^2+b*y^2+c*z^2+d*w^2,
       b*k+c*m+d*n,a*x^3+b*y^3+c*z^3+d*w^3,b*y*k+c*z*m+d*w*n,
       x*(b*k+c*m+d*n)+d*(y*(y-x)*e+z*(z-x)*f),d*(e*k+f*m)] := by
  dsimp only
  constructor
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [stages]
  · funext i
    fin_cases i <;>
      simp [read4,outputPrefix,tD,tE,tF,tG,t1,t2,tB,tC,Φ,stages,
        dotProduct,Fin.sum_univ_succ,mul_div_cancel₀ _ hx] <;>
      first | (ring; done) | (field_simp [hx]; ring)

/-- A universal necessary identity for four explicit stages. It
does not assume order conditions or distinct abscissae. -/
theorem four_stage_identity (A : Matrix (Fin 4) (Fin 4) R) (b : Fin 4→R)
    (hA : ∀ i j,i≤j→A i j=0) :
    let r := read4 (outputPrefix A b 4)
    let x := A 1 0
    let z := A 3 0 + A 3 1 + A 3 2
    (r 5-z*r 3)*(r 6-x*r 3) = r 7*(r 4-(x+z)*r 2+x*z*r 1) := by
  have he : A=!![0,0,0,0;A 1 0,0,0,0;A 2 0,A 2 1,0,0;
      A 3 0,A 3 1,A 3 2,0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hA]
  generalize A 1 0 = x at he ⊢
  generalize A 2 0 = u at he ⊢
  generalize A 2 1 = v at he ⊢
  generalize A 3 0 = l at he ⊢
  generalize A 3 1 = m at he ⊢
  generalize A 3 2 = n at he ⊢
  rw [he]
  simp [read4,outputPrefix,tD,tE,tF,tG,t1,t2,tB,tC,Φ,
    dotProduct,Fin.sum_univ_succ]
  ring

/-- Interpolation of the three nonconstant bush moments.
The fourth nonzero node provides one free output weight. -/
theorem moment_weights [CharZero K] (x y z w M B D : K)
    (hx : x≠0) (hy : y≠0) (hz : z≠0) (hw : w≠0)
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z) (hwx : w≠x) (hwy : w≠y) :
    ∃ a b c d : K, c≠0 ∧ d≠0 ∧
      a*x+b*y+c*z+d*w=M ∧
      a*x^2+b*y^2+c*z^2+d*w^2=B ∧
      a*x^3+b*y^3+c*z^3+d*w^3=D := by
  let den := z*(z-x)*(z-y)
  have hd : den≠0 := mul_ne_zero (mul_ne_zero hz (sub_ne_zero.mpr hxz.symm)) (sub_ne_zero.mpr hyz.symm)
  let N := D-(x+y)*B+x*y*M
  let Q := w*(w-x)*(w-y)
  have hQ : Q≠0 := mul_ne_zero (mul_ne_zero hw (sub_ne_zero.mpr hwx)) (sub_ne_zero.mpr hwy)
  have hex : ∃ d : K,d≠0 ∧ N-d*Q≠0 := by
    by_cases h : N-Q=0
    · refine ⟨2,by norm_num,?_⟩
      intro ht
      apply hQ
      linear_combination h - ht
    · exact ⟨1,one_ne_zero,by simpa using h⟩
  obtain ⟨d,hd0,hN⟩ := hex
  let M' := M-d*w
  let B' := B-d*w^2
  let D' := D-d*w^3
  let a := (D'-(y+z)*B'+y*z*M')/(x*(x-y)*(x-z))
  let b := (D'-(x+z)*B'+x*z*M')/(y*(y-x)*(y-z))
  let c := (N-d*Q)/den
  have hc : c≠0 := div_ne_zero hN hd
  have hc' : c=(D'-(x+y)*B'+x*y*M')/(z*(z-x)*(z-y)) := by
    dsimp [c,N,Q,den,M',B',D']
    congr 1
    ring
  refine ⟨a,b,c,d,hc,hd0,?_,?_,?_⟩ <;>
    rw [hc'] <;> dsimp [a,b,M',B',D'] <;>
    field_simp [hx,hy,hz,sub_ne_zero.mpr hxy,sub_ne_zero.mpr hxy.symm,
      sub_ne_zero.mpr hxz,sub_ne_zero.mpr hxz.symm,
      sub_ne_zero.mpr hyz,sub_ne_zero.mpr hyz.symm] <;> ring

/-- Choose two distinct clocks for which either the first mixed
moment or the bush-moment polynomial is detected. -/
theorem choose_clocks [CharZero K] (M B D L E : K)
    (h : ¬(M=0 ∧ B=0 ∧ D=0 ∧ L=0 ∧ E=0)) :
    ∃ x w : K, (x=1 ∨ x=2 ∨ x=3) ∧ (w=1 ∨ w=2 ∨ w=3) ∧ x≠w ∧
      (E-w*L≠0 ∨ D-(x+w)*B+x*w*M≠0) := by
  by_contra! hf
  have h12 := hf 1 2 (Or.inl rfl) (Or.inr (Or.inl rfl)) (by norm_num)
  have h13 := hf 1 3 (Or.inl rfl) (Or.inr (Or.inr rfl)) (by norm_num)
  have h23 := hf 2 3 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (by norm_num)
  apply h
  obtain ⟨hL2,hB12⟩ := h12
  obtain ⟨hL3,hB13⟩ := h13
  obtain ⟨_,hB23⟩ := h23
  have hM : M=0 := by linear_combination (hB23-2*hB13+hB12)/2
  have hB : B=0 := by linear_combination hB12-hB13+hM
  have hD : D=0 := by linear_combination hB12+3*hB-2*hM
  have hL : L=0 := by linear_combination hL2-hL3
  have hE : E=0 := by linear_combination hL2+2*hL
  exact ⟨hM,hB,hD,hL,hE⟩

/-- In a nondegenerate moment chart, choose stage moments to make
the two remaining conditions an invertible two-by-two system. -/
theorem stage_moments (x y z w a b c d M B D L E : K)
    (hc : c≠0) (hd : d≠0) (hzw : z≠w)
    (hy : y≠0) (hyx : y≠x)
    (hM : a*x+b*y+c*z+d*w=M)
    (hB : a*x^2+b*y^2+c*z^2+d*w^2=B)
    (hD : a*x^3+b*y^3+c*z^3+d*w^3=D)
    (h : E-w*L≠0 ∨ D-(x+w)*B+x*w*M≠0) :
    ∃ k m n : K, b*k+c*m+d*n=L ∧ b*y*k+c*z*m+d*w*n=E ∧
      y*(y-x)*m-z*(z-x)*k≠0 := by
  let H := D-(x+w)*B+x*w*M
  have hH : H=b*y*(y-x)*(y-w)+c*z*(z-x)*(z-w) := by
    dsimp [H]
    rw [←hM,←hB,←hD]
    ring
  have hden : c*(z-w)≠0 := mul_ne_zero hc (sub_ne_zero.mpr hzw)
  let k : K := if E-w*L=0 then 1 else 0
  let m := (E-w*L-b*(y-w)*k)/(c*(z-w))
  let n := (L-b*k-c*m)/d
  have hm : c*(z-w)*m=E-w*L-b*(y-w)*k := by
    dsimp [m]; field_simp
  have hn : d*n=L-b*k-c*m := by dsimp [n]; field_simp
  refine ⟨k,m,n,?_,?_,?_⟩
  · linear_combination hn
  · linear_combination hm+w*hn
  · by_cases he : E-w*L=0
    · have hk : k=1 := if_pos he
      have hnz : H≠0 := h.resolve_left (not_not_intro he)
      intro ht
      apply hnz
      rw [hH]
      rw [hk,he] at hm
      rw [hk] at ht
      linear_combination -(c*(z-w))*ht+y*(y-x)*hm
    · have hk : k=0 := if_neg he
      intro ht
      rw [hk,mul_zero,sub_zero] at ht
      have hm0 : m=0 := (mul_eq_zero.mp ht).resolve_left
        (mul_ne_zero hy (sub_ne_zero.mpr hyx))
      apply he
      simp [hm0,hk] at hm
      exact hm.symm

theorem final_solve (x y z k m d L F G : K) (hd : d≠0)
    (hdet : y*(y-x)*m-z*(z-x)*k≠0) :
    ∃ e f : K, x*L+d*(y*(y-x)*e+z*(z-x)*f)=F ∧ d*(e*k+f*m)=G := by
  let U := y*(y-x)
  let V := z*(z-x)
  let det := U*m-V*k
  have hden : d*det≠0 := mul_ne_zero hd hdet
  let e := (m*(F-x*L)-V*G)/(d*det)
  let f := (U*G-k*(F-x*L))/(d*det)
  refine ⟨e,f,?_,?_⟩
  · change x*L+d*(U*e+V*f)=F
    dsimp only [e,f]
    field_simp [hd,show det≠0 from hdet]
    dsimp [det]
    ring
  · dsimp only [e,f]
    field_simp [hd,show det≠0 from hdet]
    dsimp [det]
    ring

/-- All eight elementary weights through cutoff four can be
prescribed independently with five explicit stages over a field
of characteristic zero. -/
theorem five_stage_surjective [CharZero K] (T M B L D E F G : K) :
    ∃ A : Matrix (Fin 5) (Fin 5) K, ∃ b : Fin 5→K,
      (∀ i j,i≤j→A i j=0) ∧
      read4 (outputPrefix A b 4)=![T,M,B,L,D,E,F,G] := by
  by_cases h : M=0 ∧ B=0 ∧ D=0 ∧ L=0 ∧ E=0
  · obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
    let e := (G-F)/4
    let f := -G/4
    have hh := stages_read (1:K) 2 2 2 0 2 1 e f 0 1 1 (-2) T one_ne_zero
    refine ⟨_,_,hh.1,hh.2.trans ?_⟩
    funext i
    fin_cases i <;> simp [e,f] <;> ring
  · obtain ⟨x,w,hx,hw,hxw,hdet⟩ := choose_clocks M B D L E h
    let y : K := 4
    let z : K := 5
    have hx0 : x≠0 := by rcases hx with h|h|h <;> rw [h] <;> norm_num
    have hw0 : w≠0 := by rcases hw with h|h|h <;> rw [h] <;> norm_num
    have hxy : x≠y := by rcases hx with h|h|h <;> rw [h] <;> norm_num [y]
    have hxz : x≠z := by rcases hx with h|h|h <;> rw [h] <;> norm_num [z]
    have hwy : w≠y := by rcases hw with h|h|h <;> rw [h] <;> norm_num [y]
    have hwz : w≠z := by rcases hw with h|h|h <;> rw [h] <;> norm_num [z]
    have hy0 : y≠0 := by norm_num [y]
    obtain ⟨a,b,c,d,hc,hd,hM,hB,hD⟩ :=
      moment_weights x y z w M B D hx0 hy0 (by norm_num [z]) hw0 hxy hxz
        (by norm_num [y,z]) hxw.symm hwy
    obtain ⟨k,m,n,hL,hE,hdet'⟩ :=
      stage_moments x y z w a b c d M B D L E hc hd hwz.symm hy0 hxy.symm hM hB hD hdet
    obtain ⟨e,f,hF,hG⟩ := final_solve x y z k m d L F G hd hdet'
    have hh := stages_read x y z w k m n e f a b c d T hx0
    refine ⟨_,_,hh.1,hh.2.trans ?_⟩
    rw [hM,hB,hD,hL,hE,hF,hG]

/-- Every actual RK elementary-weight prefix through cutoff four
has an explicit five-stage realization, irrespective of the
size or sparsity of its source tableau. -/
theorem compress_individual [CharZero K] {s : Nat}
    (A : Matrix (Fin s) (Fin s) K) (b : Fin s→K) :
    ∃ D : Matrix (Fin 5) (Fin 5) K,∃ d : Fin 5→K,
      (∀ i j,i≤j→D i j=0) ∧ outputPrefix D d 4=outputPrefix A b 4 := by
  let r := read4 (outputPrefix A b 4)
  obtain ⟨D,d,hD,hd⟩ := five_stage_surjective (r 0) (r 1) (r 2) (r 3) (r 4) (r 5) (r 6) (r 7)
  refine ⟨D,d,hD,output_read4_injective D d A b ?_⟩
  rw [hd]
  funext i
  fin_cases i <;> rfl

/-- A target requiring five stages: the two mixed/reordered
fourth-order weights are one, and every other weight is zero. -/
theorem five_stage_worst_case [CharZero K] :
    (∃ A : Matrix (Fin 5) (Fin 5) K, ∃ b : Fin 5→K,
      (∀ i j,i≤j→A i j=0) ∧
      read4 (outputPrefix A b 4)=![0,0,0,0,0,1,1,0]) ∧
    ¬(∃ A : Matrix (Fin 4) (Fin 4) K, ∃ b : Fin 4→K,
      (∀ i j,i≤j→A i j=0) ∧
      read4 (outputPrefix A b 4)=![0,0,0,0,0,1,1,0]) := by
  refine ⟨five_stage_surjective 0 0 0 0 0 1 1 0,?_⟩
  rintro ⟨A,b,hA,hb⟩
  have h := four_stage_identity A b hA
  dsimp only at h
  rw [hb] at h
  norm_num at h

end
end RKResearch.Certified.OrderFourIndividualWidth
