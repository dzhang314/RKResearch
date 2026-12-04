module

public import RKCert.ReviewedNative.ScalarFibreGuardedContext
public import RKCert.ReviewedNative.PolynomialBivariateProjection

@[expose] public section

/-! Reduce a genuine integer bivariate pencil after the variable denoting
the opening ratio has acquired a normalized residue. The resulting
univariate packed identity is evaluated in the complete diagonal algebra. -/
namespace RKResearch.Certified.Graded.ScalarFibreReduction.Guarded
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing
local notation "val" => IntegerPolyRootReplay.eval

def plug (u : ZP) : Bivariate.Outer→Expr
  | []=>.atom []
  | c::cs=>.plus c (.times (.atom u) (plug u cs))

theorem plug_value {R : Type*} [CommRing R] (g : R) (u : ZP) (e : Bivariate.Outer) :
    Packing.read g (plug u e)=Bivariate.value g (val u g) e:=by
  induction e with
  | nil=>rfl
  | cons c cs ih=>simp only [plug,Packing.read,Bivariate.value,ih]

variable {A K Q : Type*} [CommRing A] [Field K] [CommRing Q] {p : ℤ} {D : ZP} {f : A→+*K} {q : A→+*Q}

theorem Context.expr (B : Context p D f q) (e : Expr) :
    Presented f q (Packing.read B.physical e) (Packing.read B.residue e):=by
  let x : Paired.common f q:=⟨(B.physical,B.residue),B.seed⟩
  have H:=(Packing.read x e).property
  change Presented f q (Paired.left f q (Packing.read x e)) (Paired.right f q (Packing.read x e)) at H
  rw [ReducedNumerator.map_expr,ReducedNumerator.map_expr] at H
  exact H

theorem Context.bivariate (B : Context p D f q) {x : K} {z : Q} (h : Presented f q x z) (e : Bivariate.Outer) :
    Presented f q (Bivariate.value B.physical x e) (Bivariate.value B.residue z e):=by
  induction e with
  | nil=>
    change Presented f q (0:K) (0:Q)
    simpa only [map_zero] using Presented.of_source f q (0:A)
  | cons c cs ih=>exact (B.expr c).add (h.mul ih)

theorem Context.named_outer (B : Context p D f q) {x : K} {u out : ZP} (h : Presented f q x (val u B.residue))
    (e : Bivariate.Outer) (c : Witness) (ok : c.check p D out (plug u e)=true) :
    Presented f q (Bivariate.value B.physical x e) (val out B.residue):=by
  have left:=B.bivariate h e
  rw [←plug_value,c.identifies ok B.residue B.characteristic B.vanishes] at left
  exact left

end RKResearch.Certified.Graded.ScalarFibreReduction.Guarded
