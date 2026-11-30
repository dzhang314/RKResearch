module

public import NativeCloneTheta

@[expose] public section

namespace ERKPhysical.ClockMesh
open Cards Finset Polynomial ERK11CloneLagrange
open scoped Matrix
set_option maxRecDepth 125000
set_option maxHeartbeats 1000000

private theorem regularPool (f : Fin 17→ℝ) (k : Nat) (hk:k≠7) :
    pool f k=f (atStage (activeAt k)) := by
  simp [pool,poolNat,hk]

private theorem doublePool (f : Fin 17→ℝ) :
    pool f 7=(f 12+f 13)/2 := by
  rfl

private theorem phys0 : atStage (activeAt 0)=(0:Fin 17) := by decide +kernel
private theorem naddr0 : nodeIds[0]! =1304 := by decide +kernel
private theorem phys1 : atStage (activeAt 1)=(6:Fin 17) := by decide +kernel
private theorem naddr1 : nodeIds[1]! =8 := by decide +kernel
private theorem phys2 : atStage (activeAt 2)=(7:Fin 17) := by decide +kernel
private theorem naddr2 : nodeIds[2]! =0 := by decide +kernel
private theorem phys3 : atStage (activeAt 3)=(8:Fin 17) := by decide +kernel
private theorem naddr3 : nodeIds[3]! =1 := by decide +kernel
private theorem phys4 : atStage (activeAt 4)=(9:Fin 17) := by decide +kernel
private theorem naddr4 : nodeIds[4]! =2 := by decide +kernel
private theorem phys5 : atStage (activeAt 5)=(10:Fin 17) := by decide +kernel
private theorem naddr5 : nodeIds[5]! =9 := by decide +kernel
private theorem phys6 : atStage (activeAt 6)=(11:Fin 17) := by decide +kernel
private theorem naddr6 : nodeIds[6]! =5 := by decide +kernel
private theorem phys8 : atStage (activeAt 8)=(14:Fin 17) := by decide +kernel
private theorem naddr8 : nodeIds[8]! =125 := by decide +kernel
private theorem naddr7 : nodeIds[7]! =3 := by decide +kernel

/-- The actual old compact clocks, written using the literal address
list. The one extra old x site is needed only by the y receiver. -/
theorem oldSitesClock (r : Fin 2)
    (hx : r.val=1 → (A *ᵥ 1) 14=v 125) (k : Fin (nOld r)) :
    pool (A *ᵥ 1) k.val=site r k := by
  have hz : v 8=(1:ℝ)/3 := by simpa only [Int.cast_one, Nat.cast_ofNat] using (literal_rep 1 3) 8 (by decide +kernel)
  have h := k.isLt
  unfold nOld at h
  have every : k.val=0∨k.val=1∨k.val=2∨k.val=3∨k.val=4∨k.val=5∨k.val=6∨k.val=7∨k.val=8 :=
    by omega
  have addr : oldAddr r k=nodeIds[k.val]! := oldAddrFinal r k
  rw [site,addr]
  rcases every with h0|h1|h2|h3|h4|h5|h6|h7|h8
  · rw [h0,regularPool _ 0 (by decide),phys0,naddr0]
    rw [literalInitialClock]
    exact zero_V.symm
  · rw [h1,regularPool _ 1 (by decide),phys1,naddr1]
    rw [literalSeventhClock,hz]
  · rw [h2,regularPool _ 2 (by decide),phys2,naddr2]
    exact literalHighClock (0:Fin 7)
  · rw [h3,regularPool _ 3 (by decide),phys3,naddr3]
    exact literalHighClock (1:Fin 7)
  · rw [h4,regularPool _ 4 (by decide),phys4,naddr4]
    exact literalHighClock (2:Fin 7)
  · rw [h5,regularPool _ 5 (by decide),phys5,naddr5]
    exact literalHighClock (3:Fin 7)
  · rw [h6,regularPool _ 6 (by decide),phys6,naddr6]
    exact literalHighClock (4:Fin 7)
  · rw [h7,doublePool,naddr7,repeatedU,repeatedV]
    ring
  · rw [h8,regularPool _ 8 (by decide),phys8,naddr8]
    exact hx (by omega)

theorem literalCloneClock (r : Fin 2)
    (hx : r.val=1 → (A *ᵥ 1) 14=v 125) : (A *ᵥ 1) (cloneIdx r)=xFresh r := by
  have hT : oldNull r ⬝ᵥ (1:Fin 17→ℝ)=0 := by
    have hr : r=(0:Fin 2)∨r=(1:Fin 2) := by omega
    rcases hr with rfl|rfl
    · exact literalFirstThetaEmpty
    · exact literalSecondThetaEmpty
  rw [literalCloneRead,hT,mul_zero,add_zero,nativeCompactRead]
  simp_rw [oldSitesClock r hx]
  exact trueCardinalLinear r

theorem nativeX : (A *ᵥ 1) 14=v 125 :=
  literalCloneClock 0 (fun h=>False.elim (by change (0:Nat)=1 at h; omega))

theorem nativeY : (A *ᵥ 1) 15=v 7 :=
  literalCloneClock 1 (fun _=>nativeX)

#print axioms literalDeltaX
#print axioms nativeX
#print axioms nativeY
end ERKPhysical.ClockMesh
