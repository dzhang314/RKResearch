module

public import VerticalFourthSquare
public import FifthCores

@[expose] public section
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000
namespace RKCert.DIRK13VerticalFifth
open RKCert.DIRK13VerticalFourth RKCert.DIRK13SignedChronology RKCert.DIRK13RankOne
variable {R : Type u} [Lean.Grind.CommRing R]

def dd (t : R):=t^2-6*t+1
def vv (t : R):=t^2-4*t+1
def ds (t z : R):=(z-1)+(z-t)

theorem fifthCore (t z : R) :
    aCore t z*eCore t z+bCore t z*cCore t z=9*dd t*sh t z*(theta t z)^3 := by
  simp only [aCore,bCore,cCore,eCore,dd,sh,theta]; grind

theorem fifthCoreDerivative (t z : R) :
    aCoreD t z*eCore t z+aCore t z*eCoreD t z+bCoreD t z*cCore t z+bCore t z*cCoreD t z=
    9*dd t*(ds t z*(theta t z)^3+3*sh t z*(theta t z)^2*dd t) := by
  simp only [aCoreD,bCoreD,cCoreD,eCoreD,aCore,bCore,cCore,eCore,dd,sh,ds,theta]; grind

def gapScale (t u : R) := 120*aa t*bb t*uu u*dd t*vv t
def pa (t u : R):=2*aa t*bb t*uu u*vv t
def pb (t u : R):=(-5)*aa t*(uu u)^2*vv t
def pc0 (t : R):=(-4)*bb t
def pe (u : R):=(-10)*uu u
def sr1 (t u z : R):=pa t u*z^2*aCore t z
def sr2 (t u z : R):=pb t u*z^2*bCore t z
def sb1 (t u z : R):=pc0 t*gap u z*cCore t z
def sb2 (t u z : R):=pe u*gap u z*eCore t z
def lead (t u : R):=(-180)*aa t*bb t*(uu u)^2*vv t*dd t

/-- Pure polynomial identity even at zeros of every chart guard. -/
theorem fifthCleared (t u z : R) :
    sr1 t u z*sb2 t u z-sr2 t u z*sb1 t u z=
      lead t u*z^2*gap u z*sh t z*(theta t z)^3 := by
  calc
    _=(-20)*aa t*bb t*(uu u)^2*vv t*z^2*gap u z*
       (aCore t z*eCore t z+bCore t z*cCore t z) := by
         simp only [sr1,sr2,sb1,sb2,pa,pb,pc0,pe]; grind
    _=_ := by rw [fifthCore]; simp only [lead]; grind

/-- At the queried physical label the four gap entries have the checked
literal common-denominator interpolation, valid on both fourth-slope charts. -/
structure GapData (t u z : R) (f g : ReadPair R) : Prop where
  r1 : gapScale t u*scalarGap f z=sr1 t u z
  r2 : gapScale t u*scalarGap g z=sr2 t u z
  b1 : gapScale t u*headGap f z=sb1 t u z
  b2 : gapScale t u*headGap g z=sb2 t u z

theorem fifthOfActual (N : Mat R s) (y v h : Vec R s) (i : Fin s)
    (f g : ReadPair R) (t u : R)
    (hn : Lower N) (hf : Paid N y v h f) (hg : Paid N y v h g)
    (pf : NullBefore i (feature y v h f.M f.Q))
    (pg : NullBefore i (feature y v h g.M g.Q))
    (table : GapData t u (y i) f g) :
    v i*(lead t u*(y i)^2*gap u (y i)*sh t (y i)*(theta t (y i))^3)=0 ∧
    h i*(lead t u*(y i)^2*gap u (y i)*sh t (y i)*(theta t (y i))^3)=0 := by
  have eo:=two_null_products N y v h i f g hn hf hg pf pg
  have e:lead t u*(y i)^2*gap u (y i)*sh t (y i)*(theta t (y i))^3=
      (gapScale t u)^2*crossGap f g (y i) := by
    rw [←fifthCleared,←table.r1,←table.r2,←table.b1,←table.b2]
    simp only [crossGap]; grind
  rw [e]; constructor
  · calc
      _=(gapScale t u)^2*(v i*crossGap f g (y i)) := by grind
      _=_ := by rw [eo.1]; grind
  · calc
      _=(gapScale t u)^2*(h i*crossGap f g (y i)) := by grind
      _=_ := by rw [eo.2]; grind

private theorem cancel {K : Type u} [Lean.Grind.Field K] {x y : K}
    (nz:x≠0) (van:x*y=0) : y=0 := by
  have e:=Lean.Grind.Field.mul_inv_cancel nz
  calc
    _=(x*x⁻¹)*y := by rw [e]; grind
    _=x⁻¹*(x*y) := by grind
    _=0 := by rw [van]; grind
private theorem nzmul {K : Type u} [Lean.Grind.Field K] {x y : K}
    (hx:x≠0) (hy:y≠0) : x*y≠0 := fun e=>hy (cancel hx e)
private theorem nzpow {K : Type u} [Lean.Grind.Field K] {x : K}
    (hx:x≠0) (n : Nat) : x^n≠0 := by
  induction n with
  | zero => intro h; have ne:(0:K)≠1:=Lean.Grind.Field.zero_ne_one; grind
  | succ n ih => rw [Lean.Grind.Semiring.pow_succ]; exact nzmul ih hx

/-- Every physical observation, scalar or vertical, at a proper site must
have one of the four already-permitted clock numbers. -/
theorem proper_fifth_cannot_be_fresh {K : Type u} [Lean.Grind.Field K] {s : Nat}
    (N : Mat K s) (y v h : Vec K s) (i : Fin s) (f g : ReadPair K) (t u : K)
    (hn : Lower N) (hf : Paid N y v h f) (hg : Paid N y v h g)
    (pf : NullBefore i (feature y v h f.M f.Q))
    (pg : NullBefore i (feature y v h g.M g.Q))
    (table : GapData t u (y i) f g)
    (hw : v i≠0 ∨ h i≠0) (proper:y i≠0) (regular:lead t u≠0)
    (outside:gap u (y i)≠0) (old2:sh t (y i)≠0) : theta t (y i)=0 := by
  obtain ⟨ev,eh⟩:=fifthOfActual N y v h i f g t u hn hf hg pf pg table
  have zero:lead t u*(y i)^2*gap u (y i)*sh t (y i)*(theta t (y i))^3=0:=by
    rcases hw with a|b
    · exact cancel a ev
    · exact cancel b eh
  apply Classical.byContradiction; intro nz
  exact (nzmul (nzmul (nzmul (nzmul regular (nzpow proper 2)) outside) old2) (nzpow nz 3)) zero

/-- The distinguishing difference with the zero clock: the determinant
vanishes there by z², but the signed vR=hB equation still tests B(0).
A physical nonzero head at a previously unseen zero is genuinely ruled out. -/
theorem unseen_zero_cannot_carry_head {K : Type u} [Lean.Grind.Field K] {s : Nat}
    (N : Mat K s) (y v h : Vec K s) (i : Fin s) (f g : ReadPair K) (t u : K)
    (hn : Lower N) (hf : Paid N y v h f) (hg : Paid N y v h g)
    (pf : NullBefore i (feature y v h f.M f.Q))
    (pg : NullBefore i (feature y v h g.M g.Q))
    (table : GapData t u (y i) f g) (z:y i=0)
    (cunit:pc0 t≠0) (eunit:pe u≠0) (new0:gap u 0≠0)
    (scalar:9*dd t*sh t 0*(theta t 0)^3≠0) : h i=0 := by
  apply Classical.byContradiction; intro nz
  have r1:=null_read_projection N y v h i f hn hf pf
  have r2:=null_read_projection N y v h i g hn hg pg
  have eq (F : ReadPair K) (ha:v i*scalarGap F (y i)=h i*headGap F (y i))
      (rr:gapScale t u*scalarGap F (y i)=0) : gapScale t u*headGap F (y i)=0 := by
    apply cancel nz
    calc
      _=gapScale t u*(h i*headGap F (y i)) := by grind
      _=v i*(gapScale t u*scalarGap F (y i)) := by rw [←ha]; grind
      _=0 := by rw [rr]; grind
  have a:=eq f r1 (by rw [table.r1,z];simp only [sr1];grind)
  have b:=eq g r2 (by rw [table.r2,z];simp only [sr2];grind)
  rw [table.b1,z] at a
  rw [table.b2,z] at b
  have ec:=cancel (nzmul cunit new0) a
  have ee:=cancel (nzmul eunit new0) b
  apply scalar
  rw [←fifthCore,ec,ee]; grind

/-- Tangency test at either of the two already regular proper labels.
A second line would force all four entries and therefore the determinant
derivative to vanish; its root is actually simple there. -/
theorem simple_old_cannot_split {K : Type u} [Lean.Grind.Field K] {s : Nat}
    (N : Mat K s) (y v h : Vec K s) (i j : Fin s) (f g : ReadPair K) (t u : K)
    (hn : Lower N) (hf : Paid N y v h f) (hg : Paid N y v h g)
    (pf : NullBefore j (feature y v h f.M f.Q))
    (pg : NullBefore j (feature y v h g.M g.Q))
    (table : GapData t u (y j) f g) (old:i.val≤j.val) (same:y i=y j)
    (av:pa t u*(y j)^2≠0) (bv:pb t u*(y j)^2≠0)
    (cv:pc0 t*gap u (y j)≠0) (ev:pe u*gap u (y j)≠0)
    (sr:sh t (y j)=0) (dr:9*dd t*(ds t (y j)*(theta t (y j))^3)≠0) :
    v i*h j-v j*h i=0 := by
  apply Classical.byContradiction; intro ind
  obtain ⟨r1,b1⟩:=true_plane_zeroes N y v h i j f hn hf old same pf ind
  obtain ⟨r2,b2⟩:=true_plane_zeroes N y v h i j g hn hg old same pg ind
  have z1:sr1 t u (y j)=0:=by rw [←table.r1,r1]; grind
  have z2:sr2 t u (y j)=0:=by rw [←table.r2,r2]; grind
  have z3:sb1 t u (y j)=0:=by rw [←table.b1,b1]; grind
  have z4:sb2 t u (y j)=0:=by rw [←table.b2,b2]; grind
  have a:=cancel av z1; have b:=cancel bv z2; have c:=cancel cv z3; have e:=cancel ev z4
  have gate:=fifthCoreDerivative t (y j)
  rw [a,b,c,e,sr] at gate; apply dr; grind

/-- At the previously pure vertical label the two head gaps already
vanish, so a second scalar direction forces both scalar cores to vanish,
contrary to the *undifferentiated* core identity. -/
theorem old_vertical_cannot_split {K : Type u} [Lean.Grind.Field K] {s : Nat}
    (N : Mat K s) (y v h : Vec K s) (i j : Fin s) (f g : ReadPair K) (t u : K)
    (hn : Lower N) (hf : Paid N y v h f) (hg : Paid N y v h g)
    (pf : NullBefore j (feature y v h f.M f.Q))
    (pg : NullBefore j (feature y v h g.M g.Q))
    (table : GapData t u (y j) f g) (old:i.val≤j.val) (same:y i=y j)
    (av:pa t u*(y j)^2≠0) (bv:pb t u*(y j)^2≠0)
    (notOld:9*dd t*sh t (y j)*(theta t (y j))^3≠0) :
    v i*h j-v j*h i=0 := by
  apply Classical.byContradiction; intro ind
  obtain ⟨r1,_⟩:=true_plane_zeroes N y v h i j f hn hf old same pf ind
  obtain ⟨r2,_⟩:=true_plane_zeroes N y v h i j g hn hg old same pg ind
  have z1:sr1 t u (y j)=0:=by rw [←table.r1,r1]; grind
  have z2:sr2 t u (y j)=0:=by rw [←table.r2,r2]; grind
  have a:=cancel av z1; have b:=cancel bv z2
  apply notOld; rw [←fifthCore,a,b]; grind

#print axioms fifthCore
#print axioms fifthCoreDerivative
#print axioms proper_fifth_cannot_be_fresh
#print axioms unseen_zero_cannot_carry_head
#print axioms simple_old_cannot_split
#print axioms old_vertical_cannot_split
end RKCert.DIRK13VerticalFifth
