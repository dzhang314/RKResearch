"""Finalize the generated wrapper with explicit matrix map and scalar types."""
from pathlib import Path
p = Path('core/RKCert/ReviewedNative/ERK11Augmented.lean')
s = p.read_text().replace('B.map f','Matrix.map B f')
s = s.replace('  have hA : Matrix.map B f = f D • A := by rw [show A = _ from rfl, smul_smul, hu, one_smul]','''  have hA : Matrix.map B f = f D • A := by
    change _ = f D • ((↑d⁻¹ : R) • Matrix.map B f)
    rw [smul_smul, hu, one_smul]''')
s = s.replace('  have hb : f ∘ bD = f D • b := by rw [show b = _ from rfl, smul_smul, hu, one_smul]','''  have hb : f ∘ bD = f D • b := by
    change _ = f D • ((↑d⁻¹ : R) • (f ∘ bD))
    rw [smul_smul, hu, one_smul]''')
s = s.replace('  simp [A, B, not_lt_of_ge hij, f]','''  change (↑d⁻¹ : R) * f (B i j) = 0
  have e : B i j = 0 := by simp [B, not_lt_of_ge hij]
  rw [e, map_zero, mul_zero]''')
p.write_text(s)
