# Erratum: the original \(Yh\) self in the one-between polar replay

This repairs the scalar-regular marked-gcd calculation in the
[one-between vertical quadratic cap](../dirk14-three-copy-vertical-quadratic-one-between-cap/README.md)
without changing its frozen source bytes. The **same scoped
conclusion survives**. The original 45-read positive local
fifth, the direct regular-fifth/regular-sixth resultant, and
the original scalar-polar collision checks are unaffected.

Let \(p_0,p_1\) represent the earlier actual inputs
\(h+\kappa g\), \(Yh+\kappa g\) on the original
available donors. At a separated candidate with clock \(Z\)
and height \(k\), the departures on the one new self are
respectively \(k-p_0(Z)\) and **\(Zk-p_1(Z)\)**.
The original frozen \(\texttt{polar.py}\) used \(k-p_1(Z)\)
in the scalar-regular second polynomial. This was not the
literal original \(Yh\) input; it is replaced here.

Precisely, if the original scalar test gives
\(k=-J_*/D_*\) at live \(D_*\), the self numerator of
the cleared second marked polynomial is
\(-ZJ_*-p_1 D_*\). The first numerator remains
\(-J_*-p_0D_*\). The replay applies only this correction
to the byte-pinned source before checking the exact
quotient-field polynomials.

The corrected replay finds:

* Separated fifth-scalar polar \(r^2-3r+1=0\):
  the scalar-polar sixth still forces \(Z=u\), and
  at a live sixth scalar pivot the two **original**
  marked equations have constant gcd after discarding
  only already excluded collisions and poles.
* The three regular-fifth scalar-polar fields
  still force respectively \(Z=u,r,1\). The
  undivided scalar collision calculations never
  used the corrected marked numerator.

Thus the original six-row exclusion applies with
exactly the same all-live, nonzero-\(\delta\),
one-between chronology hypotheses. No other topology
or width bound is asserted.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
