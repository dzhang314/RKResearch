module

public import RKCert.ReviewedNative.DIRK11LiteralOrderBridge
public import RKCert.ReviewedNative.DIRK11EarlyRadauRatio

@[expose] public section

/-! Assemble all low data of the tied chart from its fixed forward
rows, rather than assuming tests on E2, E3, E4 or A h. -/
namespace RKResearch.Certified.Graded.DualMoment11.Jacobi

open Polynomial
open scoped Polynomial Matrix
variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]

/-- Eight reverse equations and four fixed forward rows. Only the
three old unweighted ghost row sums are supplied as separate reads. -/
structure TiedSource (A : Matrix ι ι K) (b g t : ι→K) (o : ι)
    (S : SupportGeometry b g t o) (a : Fin 6) (P : K[X]) (u x y : K) where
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
  sum : x+y=6/5
  prod : x*y=3/10
  tcA : t (S.pure a)=u
  tcD : t S.dirty=u
  tcX : t (S.ghost 3)=1-(1-u)*x
  tcY : t (S.ghost 4)=1-(1-u)*y
  pureRow : ∀ v : ι→K, mat A v (S.pure a)=
    (1-u)*(radauTap x y*v (S.ghost 3)+radauTap y x*v (S.ghost 4)+(1/9)*v o)
  dirtyOrigin : o≠S.dirty
  dirtyUnweighted : b S.dirty=0
  dirtyColumn : ∃ α β : K, mat A S.dirtyColumn=α • S.dirtyColumn+β • S.barycentric
  dirtyRow : ∀ v : ι→K, mat A v S.dirty=((1-u)/2)*(v o+v S.dirty)
  earlyX : ∀ v : ι→K, mat A v (S.ghost 3)=(1-u)*(
    earlyRho x y*earlyYDirt y*v S.dirty+earlyXY x y*v (S.ghost 4)+(1-x)*v (S.ghost 3)+
      (x-earlyRho x y*earlyYDirt y-earlyXY x y-(1-x))*v o)
  earlyY : ∀ v : ι→K, mat A v (S.ghost 4)=(1-u)*(
    earlyYDirt y*v S.dirty+earlyYSelf y*v (S.ghost 4)+(y-earlyYDirt y-earlyYSelf y)*v o)
  lateGhostClock : ∀ j, j≠3 → j≠4 → nodes A (S.ghost j)=1-t (S.ghost j)

/-- Data of the concrete ghost-mass solve. The low six are the only
ones supplied by the linear solve; the high two and rel(9) follow. -/
structure TiedScalar (b g t : ι→K) (o : ι)
    (S : SupportGeometry b g t o) (u x y lead eps : K) (Γ δ : K[X]) where
  aLive : u≠1
  gammaLive : lead≠0
  Γdegree : Γ.natDegree=3 ∧ Γ.leadingCoeff=lead
  δdegree : δ.natDegree≤6
  δderDegree : (derivative δ).natDegree≤5
  δzero : δ.eval 0=0
  gapX : ∀ i, i≠S.ghost 3 → t i≠t (S.ghost 3)
  gapY : ∀ i, i≠S.ghost 4 → t i≠t (S.ghost 4)
  locations : ∀ i, b i=0 ∨ t i=u ∨ t i=1 ∨ (derivative δ).eval (t i)=0
  coupled : ∀ i, (g i*Γ.eval (t i)-b i*(δ-eps • (X*J4)).eval (t i)) *
    (radauPair u x y).eval (t i)*(t i-1)=0
  old : ∀ j, j≠3 → j≠4 → Γ.eval (t (S.ghost j))=0
  Γx : Γ.eval (t (S.ghost 3))≠0
  small : ∀ k<6, quad g t (X^k)=0

namespace TiedSource

variable {A : Matrix ι ι K} {b g t : ι→K} {o : ι}
  {S : SupportGeometry b g t o} {a : Fin 6} {P : K[X]} {u x y : K}
  (T : TiedSource A b g t o S a P u x y)
include T

theorem origin : nodes A o=0 := by
  change mat A (1:ι→K) o=0
  simp [Matrix.mulVec,dotProduct,T.zeroRow]

theorem root_ne : x≠0 ∧ y≠0 ∧ x≠y := by
  have nx : x≠0 := fun h => by have := T.prod; rw [h,zero_mul] at this; norm_num at this
  have ny := (early_radau_denoms T.sum T.prod).1
  have nxy : x≠y := by
    intro e
    have z : t (S.ghost 3)-t (S.ghost 4)=0 := by rw [T.tcX,T.tcY,e,sub_self]
    exact (S.ghostGap 3 4 (by decide)).ne_zero z
  exact ⟨nx,ny,nxy⟩

theorem pureA : nodes A (S.pure a)=1-u := by
  change mat A (1:ι→K) (S.pure a)=_
  rw [T.pureRow]
  obtain ⟨nx,ny,nxy⟩ := T.root_ne
  have q := radau_cardinals x y T.sum T.prod nx ny nxy 0 (by decide)
  norm_num at q
  simp only [Pi.one_apply,mul_one,q]

theorem dirtyC : nodes A S.dirty=1-u := by
  change mat A (1:ι→K) S.dirty=_
  rw [T.dirtyRow]
  simp only [Pi.one_apply]
  ring

theorem earlyXC : nodes A (S.ghost 3)=(1-u)*x := by
  change mat A (1:ι→K) (S.ghost 3)=_
  rw [T.earlyX]
  simp only [Pi.one_apply,mul_one]
  ring

theorem earlyYC : nodes A (S.ghost 4)=(1-u)*y := by
  change mat A (1:ι→K) (S.ghost 4)=_
  rw [T.earlyY]
  simp only [Pi.one_apply,mul_one]
  ring

/-- The reverse equations pay the other five pure row sums once the
origin and pure a rows are correct. -/
theorem clocks
    (pure : ∀ q : K[X], q.natDegree≤10 → quad b t q=integral01 q)
    (ghost : ∀ q : K[X], q.natDegree≤7 → quad g t q=0) :
    ∀ i, nodes A i=1-t i := by
  let v := nodes A-(1-t)
  have p (k : ℕ) (hk : k≤4) : read b t k v=0 := by
    have ws (j : ℕ) (hj : j≤6) :
        row (b*t^j) (1:ι→K)=(((j+1:ℕ):K)⁻¹) := by
      have e : nodal t (1:K[X])=1 := by ext i; simp [nodal]
      rw [←nodal_pow,←e,weighted_quad,mul_one,pure _ (by rw [natDegree_X_pow];omega),
        integral01_pow]
    obtain ⟨F,_,fd,we⟩ := T.weighted k hk
    have ga : row (g*nodal t F) (1:ι→K)=0 := by
      have e : nodal t (1:K[X])=1 := by ext i; simp [nodal]
      rw [←e,weighted_quad,mul_one,ghost _ (by omega)]
    have first : read b t k (nodes A)=(((k+1:ℕ):K)⁻¹)*(((k+2:ℕ):K)⁻¹) := by
      change row (b*t^k) (mat A (1:ι→K))=_
      rw [transpose_read,we,row_left_add,row_left_smul,ga,add_zero,ws _ (by omega)]
    have second : read b t k (1-t)=(((k+1:ℕ):K)⁻¹)-(((k+2:ℕ):K)⁻¹) := by
      have e : nodal t (1-X:K[X])=1-t := by ext i; simp [nodal]
      change row (b*t^k) (1-t)=_
      rw [←e,←nodal_pow,weighted_quad,mul_sub,mul_one,←pow_succ,map_sub,
        pure _ (by rw [natDegree_X_pow];omega),pure _ (by rw [natDegree_X_pow];omega),
        integral01_pow,integral01_pow]
    change (read b t k) (nodes A-(1-t))=0
    rw [map_sub,first,second]
    have h1 : (((k+1:ℕ):K))≠0 := Nat.cast_ne_zero.mpr (by omega)
    have h2 : (((k+2:ℕ):K))≠0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [h1,h2]
    push_cast
    ring
  have v0 : v o=0 := by
    change nodes A o-(1-t o)=0
    rw [T.origin,T.originClock,sub_self,sub_self]
  have va : v (S.pure a)=0 := by
    change nodes A (S.pure a)-(1-t (S.pure a))=0
    rw [T.pureA,T.tcA,sub_self]
  have weights := weighted_five_support b g t o S a v v0 va p
  intro i
  rcases S.cover i with rfl | rfl | ⟨j,rfl⟩ | ⟨j,rfl⟩
  · rw [T.origin,T.originClock,sub_self]
  · rw [T.dirtyC,T.tcD]
  · exact sub_eq_zero.mp ((S.pureWeight j).mul_right_eq_zero.mp (weights _))
  · by_cases hx : j=3
    · subst j; rw [T.earlyXC,T.tcX]; ring
    · by_cases hy : j=4
      · subst j; rw [T.earlyYC,T.tcY]; ring
      · exact T.lateGhostClock j hx hy

theorem literal_of_ratio
    (pure : ∀ q : K[X], q.natDegree≤10 → quad b t q=integral01 q)
    (ghost : ∀ q : K[X], q.natDegree≤7 → quad g t q=0)
    (rel : S.barycentric (S.ghost 3)=earlyRho x y*S.barycentric (S.ghost 4)) :
    LiteralReads A b g t o S a P := by
  obtain ⟨nx,ny,nxy⟩ := T.root_ne
  have low := early_radau_birth A o S.dirty (S.ghost 3) (S.ghost 4) (1-u) x y
    (x-earlyRho x y*earlyYDirt y-earlyXY x y-(1-x))
    (y-earlyYDirt y-earlyYSelf y) T.sum T.prod T.origin T.dirtyC T.earlyXC T.earlyYC
    T.earlyX T.earlyY S.barycentric rel
  refine
    { clock := T.clocks pure ghost
      originClock := T.originClock
      zeroRow := T.zeroRow
      ghostOrigin := T.ghostOrigin
      ghostUnweighted := T.ghostUnweighted
      weighted := T.weighted
      V := T.V
      radau := ⟨x,y,1-u,T.sum,T.prod,nx,ny,nxy,T.pureA,T.earlyXC,T.earlyYC,T.pureRow⟩
      dirty2 := tied_dirty_birth A o S.dirty (1-u) T.origin T.dirtyC T.dirtyRow
      ghost23 := low.1
      ghostRatio4 := low.2
      dirtyOrigin := T.dirtyOrigin
      dirtyUnweighted := T.dirtyUnweighted
      dirtyColumn := T.dirtyColumn
      ghostColumnAtPure := ?_ }
  have h0 : S.barycentric o=0 := S.barycentric_off o (fun ⟨j,h⟩ => T.ghostOrigin j h)
  rw [T.pureRow,h0,mul_zero,add_zero,rel,←mul_assoc,mul_comm (radauTap x y),
    (early_ratio_cardinal T.sum T.prod nxy).2,neg_mul,neg_add_cancel,mul_zero]

/-- Tied-chart native exact-order interface. The six lower moments
are supplied by the ghost mass linear solve, not by a tree check. -/
theorem exact_order
    (pdeg : P.natDegree≤3)
    (z s : K) (J : K[X]) (mon : J.Monic) (deg : J.natDegree=7)
    (repr : J=C s*weight*pencil z)
    (non4 : (J4:K[X]).eval z≠0) (non5 : (J5:K[X]).eval z≠0)
    (vanish : ∀ i, b i=0 ∨ J.eval (t i)=0)
    (low : ∀ k<7, quad b t (X^k)=integral01 (X^k))
    (lead eps : K) (Γ δ : K[X]) (G : TiedScalar b g t o S u x y lead eps Γ δ) :
    HasOrder 11 A b ∧ ¬HasOrder 12 A b := by
  have pure := eleven_quadratures b t z s J mon deg repr vanish low
  have ghost := eight_ghost_moments b g t u x y lead eps Γ δ G.gammaLive G.δdegree
    G.δderDegree G.δzero T.sum T.prod G.Γdegree pure G.locations G.coupled G.small
  have ratio := barycentric_radau_ratio S u x y eps Γ δ G.aLive G.Γdegree.1.le
    G.δdegree G.δderDegree G.δzero T.sum T.prod T.tcX T.tcY G.gapX G.gapY pure ghost
    G.locations G.coupled T.ghostOrigin T.ghostUnweighted G.old G.Γx
  exact (T.literal_of_ratio pure ghost ratio).exact_order pdeg z s J mon deg repr non4 non5
    vanish low ghost

end TiedSource
end RKResearch.Certified.Graded.DualMoment11.Jacobi

#print axioms RKResearch.Certified.Graded.DualMoment11.Jacobi.TiedSource.clocks
#print axioms RKResearch.Certified.Graded.DualMoment11.Jacobi.TiedSource.exact_order
