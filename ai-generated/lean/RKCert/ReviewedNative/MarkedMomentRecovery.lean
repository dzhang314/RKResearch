module

public import RKCert.ReviewedNative.NineCardinalMassOffsets
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

@[expose] public section

/-! Recover a weighted functional from moments on at most n+1 still-unknown
sites. No node outside that support is inverted, and no mass is divided out. -/
namespace RKResearch.Certified.MarkedQuadrature
open ScaledNodalQuadrature
open scoped BigOperators
variable {I K : Type*} [Fintype I] [Field K]

private theorem corner_live (t : K) (xs : List K) (miss : t∉xs) : prodAt 1 t xs≠0 := by
  induction xs with
  | nil=>simp [prodAt]
  | cons a xs ih=>
    have na : t≠a:=fun u=>miss (List.mem_cons.mpr (Or.inl u))
    have ns : t∉xs:=fun u=>miss (List.mem_cons.mpr (Or.inr u))
    simpa only [prodAt,one_mul] using mul_ne_zero (sub_ne_zero.mpr na) (ih ns)

theorem fit_on_support (s : Finset I) {n : ℕ} (slots : s.card≤n+1) (c h r : I→K)
    (gap : ∀i∈s,∀j∈s,c i=c j→i=j) (known : ∀j,j∉s→h j=r j)
    (mom : ∀k≤n,MarkedQuadrature.moment h c k=MarkedQuadrature.moment r c k) : h=r := by
  classical
  funext i
  by_cases hi : i∈s
  · let xs:=((s.erase i).toList).map c
    have lim : xs.length≤n:=by
      simp only [xs,List.length_map,Finset.length_toList,Finset.card_erase_of_mem hi]
      omega
    have same:=read_agrees xs 0 (f:=MarkedQuadrature.moment h c) (h:=MarkedQuadrature.moment r c)
      (fun k _ hk=>mom k (by omega))
    rw [read_moments,read_moments] at same
    simp only [pow_zero,mul_one] at same
    have zero : ∑j,(h j-r j)*prodAt 1 (c j) xs=0:=by
      simp only [sub_mul,Finset.sum_sub_distrib,same,sub_self]
    rw [Finset.sum_eq_single i] at zero
    · apply sub_eq_zero.mp
      apply (mul_eq_zero.mp zero).resolve_right
      apply corner_live
      intro hit
      obtain ⟨j,hj,v⟩:=List.mem_map.mp hit
      have m:=Finset.mem_erase.mp (Finset.mem_toList.mp hj)
      exact m.1 (gap j m.2 i hi v)
    · intro j _ ne
      by_cases mem : j∈s
      · have hit : 1*c j∈xs:=by
          rw [one_mul]
          exact List.mem_map.mpr ⟨j,Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨ne,mem⟩),rfl⟩
        rw [prodAt_zero _ _ hit,mul_zero]
      · rw [known j mem,sub_self,zero_mul]
    · simp
  · exact known i hi

theorem affine_moment (u v c : I→K) (z : K) (k : ℕ) :
    MarkedQuadrature.moment (fun i=>u i+z*v i) c k=
      MarkedQuadrature.moment u c k+z*MarkedQuadrature.moment v c k := by
  unfold MarkedQuadrature.moment
  simp only [add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]

variable [CharZero K]

/-- Nine distinct clocks allow ordinary mass reconstruction. The ninth input is
the actual eighth-moment error, not an extra order condition. -/
theorem Merged.fit_nine_weights {w h v c : Fin 9→K} (pay : Merged w h v c)
    (gap : Function.Injective c) (u d : Fin 9→K)
    (base : ∀k≤8,MarkedQuadrature.moment u c k=(1:K)/((k+1:ℕ):K))
    (slope : ∀k≤8,MarkedQuadrature.moment d c k=if k=8 then 1 else 0) :
    w=fun i=>u i+(MarkedQuadrature.moment w c 8-(1:K)/9)*d i := by
  apply fit_on_support (n:=8) Finset.univ (by decide) _ _ _ (fun _ _ _ _ e=>gap e)
    (fun j outside=>(outside (Finset.mem_univ j)).elim)
  intro k hk
  rw [affine_moment,base k hk,slope k hk]
  by_cases top : k=8
  · subst k
    simp
  · rw [ite_eq_right top,mul_zero,add_zero,pay.mass_value k (by omega)]

end RKResearch.Certified.MarkedQuadrature
