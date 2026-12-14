module

public import RKCert.ReviewedNative.PackedScaledResidueChain

@[expose] public section

/-! Read two reusable pieces of the centered-arm circuit. The operation
indices belong to this source, not to the generated arithmetic packet. -/
namespace RKResearch.Certified.IntegerPolyRootReplay.ScaledResidueChain.CenteredArm

def squareOps : List Op := [.mul 0 0]
def pairOps : List Op := [.lin 0 2 1 (-1), .lin 1 2 1 (-1), .mul 3 4]
def tailPrefix : List Op := [.lin 0 1 1 (-1), .mul 2 4]
def tailSuffix : List Op := [.mul 3 5]

section
variable {K : Type*} [CommRing K] {x : K} {P : ZP}

private theorem sub_read (root : eval P x = 0) {i j : Nat}
    {a b : Value} {r : Row} (h : rowOK P (.lin i j 1 (-1)) r.witness a b r.out) :
    r.out.read x = a.read x - b.read x := by
  simpa only [Op.applyValues, Int.cast_one, Int.cast_neg, one_mul, neg_mul,
    sub_eq_add_neg] using row_read root h

theorem square_read (root : eval P x = 0) (c : Value) (r : Row)
    (ok : traceOK P [c] squareOps [r]) : r.out.read x = (c.read x)^2 := by
  have h : rowOK P (.mul 0 0) r.witness c c r.out := ok.1
  simpa only [Op.applyValues, pow_two] using row_read root h

theorem pair_read (root : eval P x = 0) (u v s : Value) (a b r : Row)
    (ok : traceOK P [u,v,s] pairOps [a,b,r]) :
    r.out.read x = (u.read x - s.read x) * (v.read x - s.read x) := by
  have ha : rowOK P (.lin 0 2 1 (-1)) a.witness u s a.out := ok.1
  have hb : rowOK P (.lin 1 2 1 (-1)) b.witness v s b.out := ok.2.1
  have hr : rowOK P (.mul 3 4) r.witness a.out b.out r.out := ok.2.2.1
  have he : r.out.read x = a.out.read x * b.out.read x := row_read root hr
  rw [he, sub_read root ha, sub_read root hb]

theorem tail_read (root : eval P x = 0) (w s p c : Value) (d g r : Row)
    (openOK : traceOK P [w,s,p,c] tailPrefix [d,g])
    (closeOK : traceOK P (([w,s,p,c] ++ [d.out]) ++ [g.out]) tailSuffix [r]) :
    r.out.read x = c.read x * (p.read x * (w.read x - s.read x)) := by
  have hd : rowOK P (.lin 0 1 1 (-1)) d.witness w s d.out := openOK.1
  have hg : rowOK P (.mul 2 4) g.witness p d.out g.out := openOK.2.1
  have hr : rowOK P (.mul 3 5) r.witness c g.out r.out := closeOK.1
  have he : r.out.read x = c.read x * g.out.read x := row_read root hr
  have hp : g.out.read x = p.read x * d.out.read x := row_read root hg
  rw [he, hp, sub_read root hd]

end
end RKResearch.Certified.IntegerPolyRootReplay.ScaledResidueChain.CenteredArm
