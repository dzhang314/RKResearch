# Truthful unmatched old endpoint: exact third scalar receiver veto

This completes the live-cubic case of the
[truthful-old-endpoint second-receiver chart](../erk12-twenty-r5-truthful-last-second-gate).
Keep every hypothesis there, including the true \(B_6,B_7\) source
spaces, the exact degree-eleven scalar quadrature with seven live
distinct nonendpoint receivers, and the literal calibrated signed
attachment. The known checked tableau in this chart is exact order ten.
No general claim about all real twenty-stage tableaux is made.

The second receiver law has already forced the first three distinct
nonendpoint scalar labels to begin \(\ell,t,z\), with
\[
 C=\ell^2-4\ell+1,\qquad
 t=-\ell(\ell+1)/C,\qquad \xi=\ell,
 \qquad \beta=I_\ell\sigma/I_1\sigma
                    =\ell^2(t-\ell)/(1-t).
\]
Here \(C\ne0\), \(\ell,t,z\notin\{0,1\}\) are distinct, and
\(2\ell-1\ne0\) since its zero would make \(t=1\).
The original repaired primitive for every
\(f\in V_4=\mathbb R[Y]_{\le4}\cap(Y)\) lies on
\(R(Y)(A_f+B_fY)\) with endpoint numerator \(kI_1 f/I_1\sigma\).
At the first receiver its value is \(-I_\ell f\), so the same
affine numerator at any physical node \(v\) is fixed by those two
reads:
\[
 \widetilde\delta_f(v)=R_v\left[
  -\frac{1-v}{1-\ell}\frac{I_\ell f}{R_\ell}
  +\frac{v-\ell}{1-\ell}\frac{k I_1 f}{I_1\sigma}\right].
\]
No independent assumption of honest scalar value at this grade
is made: this is the actual repaired defect of the original word.

Write \(q_v=R_v/R_\ell\).
The original observation at each earlier scalar donor is
\(O_v(f)=f(v)-\beta q_v f(1)\), since its true cubic value error
has precisely that coefficient. The ratio at the second donor is
already determined by the original second-row tap:
\[
 q_t=\frac{1-\ell}{1-t}
       \frac{P(t)-\gamma P'(\ell)}{P(\ell)},\qquad
 \gamma=\frac{(t-\ell)P(t)}{P(\ell)},\qquad
 P(Y)=Y^2(Y-1)^2 .
\]
The denominators are original nonendpoint guards. In particular
neither prior observation is guessed from nominal evaluation.
On the actual endpoint-zero subspace \(B_4\) both observations
are their literal evaluations. The two polynomials
\(Y(Y-1),Y^2(Y-1)\) show they are independent there, with
determinant \(\ell t(\ell-1)(t-1)(t-\ell)\ne0\).

At the third receiver there are exactly these two earlier nonzero
scalar donors, apart from the zero origin whose observation is zero.
The original local tap condition on the four independent input
polynomials is
\[
 I_z-q_z V_z\in\langle O_\ell,O_t\rangle,
 \qquad
 V_z=\frac{1-z}{1-\ell}I_\ell
                  +\beta\frac{z-\ell}{1-\ell}I_1 .
\]
This follows by equating the previous affine repaired defect to
the actual row \(\Gamma O-I_z\) and using \(k/I_1\sigma=-\beta/R_\ell\).
The relation forces the determinant of
\((O_\ell,O_t,I_z,V_z)\), evaluated on \(Y,Y^2,Y^3,Y^4\), to vanish.
This is necessary even without solving for either actual tap or for
\(q_z\); it does not assume quadrature conditions on a candidate
root or divide a donor coefficient.

Substituting the exact second law, the determinant is
\[
 -\frac{\ell^6 z^2(z-\ell)(\ell-2)(\ell-1)^3(\ell+1)(z-1)
              [Cz+\ell^2+\ell]^2}
          {10(2\ell-1)C^4}.
\]
This is computed over the rationals in the supplied replay.
The factors \(z=0,1,\ell\) are forbidden original clock collisions,
and \(Cz+\ell^2+\ell=0\) means \(z=t\), another collision.
The remaining exceptional coefficients also give no surviving
live-cubic real case: \(\ell=2\) would give the second clock
\(t=\ell\); \(\ell=-1\) gives \(t=0\).
The previous conditions already exclude \(\ell=0,1,1/2\) and
\(C=0\). Thus the true third row cannot exist, even before testing
any higher receiver or moment.

For an interior old third rough clock \(c\) and interior first
scalar clock, the previous exact positivity result makes the
cubic carrier live automatically, so this closes **that entire
interior truthful-last construction**, independently of the ordering
of its remaining scalar labels. The same determinant excludes every
live-carrier real exterior variant with the other original
hypotheses. The exterior **dead** cubic carrier is not addressed
here. These are architecture exclusions, not an improvement to
the unrestricted real ordinary stage bounds.

## Replay

    sha256sum -c MANIFEST.sha256
    SYMPY_GROUND_TYPES=flint python3 -B third.py

The exact checker verifies the independent actual donor rank,
full original four-input third determinant, and the exterior
coefficient cases without floating point.
