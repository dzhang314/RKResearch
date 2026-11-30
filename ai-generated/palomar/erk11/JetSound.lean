module

public import IntervalSound

@[expose] public section
open Finset
namespace ERKShort
abbrev V8 := Fin 8 → ℝ

private theorem mget {α} [Inhabited α] (f : Nat→α) (j : Fin 8) :
    (indices.map f)[j.val]! = f j.val := by
  have h : j.val<(indices.map f).size := by simpa [indices] using j.isLt
  rw [getElem!_pos (indices.map f) j.val h]
  simp [indices]

private theorem rget {α} [Inhabited α] (a : α) (j : Fin 8) :
    (Array.replicate 8 a)[j.val]! = a := by
  have h : j.val<(Array.replicate 8 a).size := by simpa using j.isLt
  rw [getElem!_pos (Array.replicate 8 a) j.val h]; simp

private theorem map_get_size {α β} [Inhabited α] [Inhabited β] (a : Array α) (f : α→β)
    (h : a.size=8) (j : Fin 8) : (a.map f)[j.val]! = f (a[j.val]!) := by
  have hj : j.val<a.size := by simpa [h] using j.isLt
  rw [getElem!_pos (a.map f) j.val (by simpa using hj),getElem!_pos a j.val hj]; simp

namespace Jet
/-- A range and an actual two-point linear expansion, not a derivative or a numerical tolerance. -/
def sec (q : Jet) (dx : V8) (sx sy : ℝ) : Prop :=
  q.d.size=8 ∧ q.x.bound sx ∧ q.x.bound sy ∧
    ∃ z : V8, (∀ j : Fin 8, (q.d[j.val]!).bound (z j)) ∧ sx-sy=∑ j,z j*dx j

theorem sec_const (a : Box) {d : V8} {x : ℝ} (ha : a.bound x) : (undiff a).sec d x x := by
  refine ⟨by simp [undiff],ha,ha,fun _ => 0,?_,by simp⟩
  intro j
  change (Array.replicate 8 zeroB)[j.val]!.bound 0
  rw [rget]
  simpa [zeroB] using Box.bound_point (0:Int)

theorem sec_add {a b : Jet} {dx : V8} {x y u v : ℝ}
    (ha : a.sec dx x y) (hb : b.sec dx u v) : (a.add b).sec dx (x+u) (y+v) := by
  rcases ha with ⟨sa,ax,ay,da,ba,eqA⟩
  rcases hb with ⟨sb,bx,by',db,bb,eqB⟩
  refine ⟨by simp [add,indices],Box.bound_add ax bx,Box.bound_add ay by',fun j => da j+db j,?_,?_⟩
  · intro j; change Box.bound ((indices.map _)[j.val]!) (da j+db j); rw [mget]
    exact Box.bound_add (ba j) (bb j)
  · simp only [add_mul,Finset.sum_add_distrib,←eqA,←eqB]; ring

theorem sec_neg {a : Jet} {dx : V8} {x y : ℝ}
    (ha : a.sec dx x y) : a.neg.sec dx (-x) (-y) := by
  rcases ha with ⟨sa,ax,ay,da,ba,eqA⟩
  refine ⟨by simpa [neg] using sa,Box.bound_neg ax,Box.bound_neg ay,fun j => -da j,?_,?_⟩
  · intro j; change (a.d.map Box.neg)[j.val]!.bound (-da j); rw [map_get_size _ _ sa]
    exact Box.bound_neg (ba j)
  · simp only [neg_mul,Finset.sum_neg_distrib,←eqA]; ring

theorem sec_mul {a b : Jet} {dx : V8} {x y u v : ℝ}
    (ha : a.sec dx x y) (hb : b.sec dx u v) : (a.mul b).sec dx (x*u) (y*v) := by
  rcases ha with ⟨sa,ax,ay,da,ba,eqA⟩
  rcases hb with ⟨sb,bx,by',db,bb,eqB⟩
  refine ⟨by simp [mul,indices],Box.bound_mul ax bx,Box.bound_mul ay by',
    fun j => da j*u+y*db j,?_,?_⟩
  · intro j; change Box.bound ((indices.map _)[j.val]!) (da j*u+y*db j); rw [mget]
    exact Box.bound_add (Box.bound_mul (ba j) bx) (Box.bound_mul ay (bb j))
  · calc x*u-y*v = (x-y)*u+y*(u-v) := by ring
         _ = _ := by
           rw [eqA,eqB,Finset.sum_mul,Finset.mul_sum,←Finset.sum_add_distrib]
           apply Finset.sum_congr rfl; intros; ring

theorem sec_inv {a q : Jet} {dx : V8} {x y : ℝ} (ha : a.sec dx x y) (hin : a.inv?=some q) :
    q.sec dx x⁻¹ y⁻¹ := by
  rcases ha with ⟨sz,ax,ay,da,ba,eqA⟩
  cases h : a.x.inv? with
  | none => simp [inv?,h] at hin
  | some v =>
    simp [inv?,h] at hin
    subst q
    obtain ⟨x0,xh⟩ := Box.bound_inv ax h
    obtain ⟨y0,yh⟩ := Box.bound_inv ay h
    refine ⟨by simpa using sz,xh,yh,fun j => (-da j)*x⁻¹*y⁻¹,?_,?_⟩
    · intro j; rw [map_get_size _ _ sz]; exact Box.bound_mul (Box.bound_mul (Box.bound_neg (ba j)) xh) yh
    · calc x⁻¹-y⁻¹ = -(x-y)*x⁻¹*y⁻¹ := by field_simp; ring
           _ = _ := by rw [eqA,←Finset.sum_neg_distrib,Finset.sum_mul,Finset.sum_mul]
                       apply Finset.sum_congr rfl; intros; ring

theorem sec_var (l : Fin 8) (x y dx : V8) (hxy : ∀ j,dx j=x j-y j)
    (bx : (variableJ l true).x.bound (x l)) (by' : (variableJ l true).x.bound (y l)) :
    (variableJ l true).sec dx (x l) (y l) := by
  refine ⟨by simp [variableJ,indices],bx,by',fun j => if l=j then 1 else 0,?_,?_⟩
  · intro j
    change Box.bound ((indices.map _)[j.val]!) _
    rw [mget]; by_cases h : l=j
    · subst j; simp [oneB,Box.bound,Box.point]
    · have hh : l.val≠j.val := fun q => h (Fin.ext q)
      simp [h,hh,zeroB,Box.bound,Box.point]
  · simp [ite_mul,hxy]
#print axioms sec_mul
#print axioms sec_inv
end Jet
end ERKShort
