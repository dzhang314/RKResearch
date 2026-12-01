module
public import ERK12RawEightTripleCrossReceipts

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.RawEightTriple

open QZeroSquare

theorem cross_cert (a b d e f n : Nat) {x y z w t : Interval}
    (hx : rowCross Interval.ops fineBox a b d = x)
    (hy : cPrim Interval.ops (fineBox e) (fineBox a) = y)
    (hz : cPrim Interval.ops (fineBox f) (fineBox a) = z)
    (hw : power Interval.ops (fineBox d) n = w)
    (hc : Interval.mul (Interval.mul (sub Interval.ops (fineBox e) (fineBox f)) x) (Interval.mul (Interval.mul y z) w) = t) :
    crossTerm Interval.ops fineBox a b d e f n = t := by
  unfold crossTerm
  rw [hx,hy,hz,hw]
  exact hc

theorem row_cert (a b d e f n : Nat) {x y z t : Interval}
    (hx : crossTerm Interval.ops fineBox a b d e f n = x)
    (hy : crossTerm Interval.ops fineBox a b e f d n = y)
    (hz : crossTerm Interval.ops fineBox a b f d e n = z)
    (hc : Interval.add (Interval.add x y) z = t) :
    affineRow Interval.ops fineBox a b d e f n = t := by
  unfold affineRow
  rw [hx,hy,hz]
  exact hc

theorem determinant_cert (a b c : Nat) {u00 u01 u02 u10 u11 u12 u20 u21 u22 : Interval}
    (h00 : tripleMatrix Interval.ops fineBox a b c 0 0 = u00)
    (h01 : tripleMatrix Interval.ops fineBox a b c 0 1 = u01)
    (h02 : tripleMatrix Interval.ops fineBox a b c 0 2 = u02)
    (h10 : tripleMatrix Interval.ops fineBox a b c 1 0 = u10)
    (h11 : tripleMatrix Interval.ops fineBox a b c 1 1 = u11)
    (h12 : tripleMatrix Interval.ops fineBox a b c 1 2 = u12)
    (h20 : tripleMatrix Interval.ops fineBox a b c 2 0 = u20)
    (h21 : tripleMatrix Interval.ops fineBox a b c 2 1 = u21)
    (h22 : tripleMatrix Interval.ops fineBox a b c 2 2 = u22)
    (hc : Interval.away (Interval.add (sub Interval.ops (Interval.mul (u00) (sub Interval.ops (Interval.mul (u11) (u22)) (Interval.mul (u12) (u21)))) (Interval.mul (u01) (sub Interval.ops (Interval.mul (u10) (u22)) (Interval.mul (u12) (u20))))) (Interval.mul (u02) (sub Interval.ops (Interval.mul (u10) (u21)) (Interval.mul (u11) (u20))))) = true) : triplePass a b c = true := by
  change Interval.away (Interval.add (sub Interval.ops (Interval.mul (tripleMatrix Interval.ops fineBox a b c 0 0) (sub Interval.ops (Interval.mul (tripleMatrix Interval.ops fineBox a b c 1 1) (tripleMatrix Interval.ops fineBox a b c 2 2)) (Interval.mul (tripleMatrix Interval.ops fineBox a b c 1 2) (tripleMatrix Interval.ops fineBox a b c 2 1)))) (Interval.mul (tripleMatrix Interval.ops fineBox a b c 0 1) (sub Interval.ops (Interval.mul (tripleMatrix Interval.ops fineBox a b c 1 0) (tripleMatrix Interval.ops fineBox a b c 2 2)) (Interval.mul (tripleMatrix Interval.ops fineBox a b c 1 2) (tripleMatrix Interval.ops fineBox a b c 2 0))))) (Interval.mul (tripleMatrix Interval.ops fineBox a b c 0 2) (sub Interval.ops (Interval.mul (tripleMatrix Interval.ops fineBox a b c 1 0) (tripleMatrix Interval.ops fineBox a b c 2 1)) (Interval.mul (tripleMatrix Interval.ops fineBox a b c 1 1) (tripleMatrix Interval.ops fineBox a b c 2 0))))) = true
  rw [h00, h01, h02, h10, h11, h12, h20, h21, h22]
  exact hc

end RKResearch.Certified.Graded.ERK12.RawEightTriple
end
