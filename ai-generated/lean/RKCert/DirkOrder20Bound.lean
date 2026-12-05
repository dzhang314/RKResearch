module
public import RKCert.DirkOrder20TwentyNine
@[expose] public section
namespace RKCert.Paired
variable {K:Type*} [Field K] [CharZero K] {s p:ℕ} {A:Fin s→Fin s→K} {b:Vec K s}
/-- An order-20 lower-triangular method over an arbitrary characteristic-zero
field requires at least 28 physical stages. -/
theorem dirk_order20_charZero_field (ha:LowerArray A) (ho:HasTreeOrderAtLeast A b p)
    (hp:20≤p) : 28≤s :=
  Nat.le_trans (by decide) (dirk_order20_twenty_nine_charZero_field ha ho hp)
end RKCert.Paired
namespace RKCert
universe u
/-- Ring form of the characteristic-zero order-20 exclusion. -/
theorem dirk_order20_charZero_ring {R:Type u} [CommRing R] [CharZero R] {s p:ℕ}
    {A:Fin s→Fin s→R} {b:Fin s→R} (ha:∀i j:Fin s,i.val<j.val → A i j=0)
    (ho:HasTreeOrderAtLeast A b p) (hp:20≤p) : 28≤s :=
  Nat.le_trans (by decide) (dirk_order20_twenty_nine_charZero_ring ha ho hp)
end RKCert

