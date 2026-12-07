module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentRead
public import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.Nat.Cast.Basic

@[expose] public section

/-! The same finite moment definitions specialize to the valuation
subring and its residue field. No separate modular model is introduced. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment

variable {R S : Type*} [CommRing R] [CommRing S]

namespace Head4

def map (f : R→+*S) (p : Head4 R) : Head4 S :=
  ⟨f p.h0,f p.h1,f p.h2,f p.h3⟩

theorem map_comb (f : R→+*S) (a : R) (p : Head4 R) (b : R) (q : Head4 R) :
    (Head4.comb a p b q).map f=Head4.comb (f a) (p.map f) (f b) (q.map f) := by
  simp only [map,Head4.comb,map_add,map_mul]

theorem map_shift (f : R→+*S) (p : Head4 R) :
    p.shift.map f=(p.map f).shift := by
  simp only [map,Head4.shift,map_zero]

theorem map_eval (f : R→+*S) (p : Head4 R) (j : ℕ) :
    f (p.eval j)=(p.map f).eval j := by
  simp only [Head4.eval,map,map_add,map_mul,map_natCast]

end Head4

namespace Read3

def map (f : R→+*S) (p : Read3 R) : Read3 S := ⟨f p.m,f p.n,f p.c⟩

theorem map_comb (f : R→+*S) (a : R) (p : Read3 R) (b : R) (q : Read3 R) :
    (Read3.comb a p b q).map f=Read3.comb (f a) (p.map f) (f b) (q.map f) := by
  simp only [map,Read3.comb,map_add,map_mul]

end Read3

namespace Vec3

def map (f : R→+*S) (p : Vec3 R) : Vec3 S := ⟨f p.u,f p.v,f p.w⟩

theorem map_add (f : R→+*S) (p q : Vec3 R) :
    (Vec3.add p q).map f=Vec3.add (p.map f) (q.map f) := by
  simp only [map,Vec3.add,_root_.map_add]

theorem map_scale (f : R→+*S) (a : R) (p : Vec3 R) :
    (Vec3.scale a p).map f=Vec3.scale (f a) (p.map f) := by
  simp only [map,Vec3.scale,map_mul]

end Vec3

def FourCols.map (f : R→+*S) (C : FourCols R) : FourCols S :=
  ⟨C.c0.map f,C.c1.map f,C.c2.map f,C.c3.map f⟩

def FourScalars.map (f : R→+*S) (q : FourScalars R) : FourScalars S :=
  ⟨f q.k0,f q.k1,f q.k2,f q.k3⟩

theorem map_readPair (f : R→+*S) (l r : Head4 R) :
    (readPair l r).map f=readPair (l.map f) (r.map f) := by
  simp only [readPair,Read3.map,Head4.map_eval,Head4.map,map_add,map_mul,map_ofNat]

theorem map_strictSlot (f : R→+*S) (x : R) (p : Read3 R) :
    f (strictSlot x p)=strictSlot (f x) (p.map f) := by
  simp only [strictSlot,Read3.map,map_sub,map_mul]

theorem map_zSlots (f : R→+*S) (x : R) (p q r s : Read3 R) :
    (zSlots x p q r s).map f=zSlots (f x) (p.map f) (q.map f) (r.map f) (s.map f) := by
  simp only [zSlots,Vec3.map,map_strictSlot,Read3.map,map_mul,map_add,map_sub,map_neg,map_ofNat]

theorem map_zRead (f : R→+*S) (x : R) (l0 l1 r0 r1 : Head4 R) :
    (zRead x l0 l1 r0 r1).map f=
      zRead (f x) (l0.map f) (l1.map f) (r0.map f) (r1.map f) := by
  simp only [zRead,map_zSlots,map_readPair]

theorem map_zColumns (f : R→+*S) (x : R) (l0 ls le r0 rh rz : Head4 R) :
    (zColumns x l0 ls le r0 rh rz).map f=
      zColumns (f x) (l0.map f) (ls.map f) (le.map f) (r0.map f) (rh.map f) (rz.map f) := by
  simp only [zColumns,FourCols.map,map_zRead]

theorem map_det3 (f : R→+*S) (a b c : Vec3 R) :
    f (det3 a b c)=det3 (a.map f) (b.map f) (c.map f) := by
  simp only [det3,Vec3.map,map_add,map_sub,map_mul]

theorem map_cofactors (f : R→+*S) (C : FourCols R) :
    (cofactors C).map f=cofactors (C.map f) := by
  simp only [cofactors,FourScalars.map,FourCols.map,map_det3,map_neg]

theorem map_segre (f : R→+*S) (q : FourScalars R) :
    f (segre q)=segre (q.map f) := by
  simp only [segre,FourScalars.map,map_sub,map_mul]

theorem map_moment_segre (f : R→+*S) (x : R) (l0 ls le r0 rh rz : Head4 R) :
    f (segre (cofactors (zColumns x l0 ls le r0 rh rz)))=
      segre (cofactors (zColumns (f x) (l0.map f) (ls.map f) (le.map f)
        (r0.map f) (rh.map f) (rz.map f))) := by
  rw [map_segre,map_cofactors,map_zColumns]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
