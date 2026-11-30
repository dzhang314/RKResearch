# Real DIRK14 disjoint active proper pole: causal ordinary-pole normalization

**Scope.** The real width-19 order-14 \(C(2)\) literal-terminal-one
full-\(E_{11}\) \(M_5\) chart, \(k=2,\ z_{\rm core}=1,\ f_5=3\),
nonzero numerical \(q\)-pools, local nonzero cubic \(h=\mu H\),
and \(Hw=0\). Take affine fourth factor \(L=x-\theta\), an
actual simple active pole \(P=LQ,\ Q(\theta)\ne0\) at a proper
fixed root \(\theta\) of \(D\), and nonzero terminal remainder.
Assume the two actual grade-four forward prefix conditions of
the [one-missing-ratio theorem](../dirk14-m5-disjoint-simple-active-one-missing-ratio/README.md):
the inputs \(CR_0,C(C-a)R_0\), with \(R_0=Q(c)-v-Q(\tau)H\),
clear their respective strict prefixes of the first two actual
proper literal cleans \(a,b\).
**No literal clean need occur at the pole**, and no chronological
retention of a zero amplitude is assumed. This extension uses
causal conjugation of two local coordinates and exactly the same
finite replay.

## 1. Actual causal two-pivot quotient, even with no zero amplitude

At a proper fixed pole the local unit and \(w\) are independent:
by the real Lobatto rule \(b\) sees the unit with positive
\(\beta_\theta\), and it kills \(w\); the latter is nonzero.
Thus at least two distinct unmasked raw amplitudes occur.
Let \(e,\ell\) be their two first distinct forward pivot rows,
\(i_e<i_\ell\), with physical amplitudes \(w_e\ne w_\ell\).
At the pole take the actual \(1,w\) trace projection \(\pi\)
and insertion \(E\) using these pivots (the separate mask
has its own indicator). They agree on polynomials in the clock
and all of \(B_\infty=\operatorname{Ann}U_r\).
Choose raw last reverse reps at every other class.
The identity \(\pi E=1\) and the physical chronology give
a lower triangular \(N'=\pi N E\) in actual reverse
retained order, as in the [same-clock two-pivot proof](../dirk14-m5-disjoint-simple-active-identity/README.md).
Indeed a raw trace column before the second forward
pivot has its first amplitude and can use only \(e\);
afterward its two pivot contributions are both to
same-or-later reverse indices. This is a support proof,
not a folded order theorem.

In reverse order the two pole coordinates are \(p_\ell,p_e\)
(there can be intervening coordinates). Write \(\beta_e,\beta_\ell\)
for their actual retained ordinary coefficients. These satisfy
\[
         \beta_\ell+\beta_e=\beta_\theta>0,\qquad
         w_\ell\beta_\ell+w_e\beta_e=0 .
\]
No individual sign is used.

* If \(w_e=0\), then \(\beta_\ell=0,\ \beta_e=\beta_\theta\).
  Keep the ordinary unit coordinate at \(e\) and scale the head
  coordinate at \(\ell\) by \(w_\ell\ne0\).
* If \(w_e\ne0\), then
  \((w_\ell-w_e)\beta_\ell=-w_e\beta_\theta\ne0\).
  In actual reverse coordinate order use
  \[
        p'_\ell=(\beta_\theta/\beta_\ell)p_\ell,\qquad
        p'_e=w_e p_e+w_\ell p_\ell .
  \]
  This is invertible and lower triangular in the entire
  chronology, regardless of any intervening coordinates;
  its inverse has the same property. It makes the ordinary
  unit coordinate at \(\ell\), with coefficient \(\beta_\theta\),
  and its later head coordinate at \(e\) ordinary silent.

Both choices put the true nonzero pooled \(qw\) at the
ordinary-silent head coordinate. The sole ordinary pole
coordinate is at the exact numerical \(\theta\), with unrestricted
signed coefficient. The previous formulas for the other clean
ratios and all off-pole head channels are unchanged.

Writing \(S_0\) for the full lower triangular basis change,
use \(\pi'=S_0\pi,\ E'=E S_0^{-1}\). Both commute with the
respective clock operators, since the two changed
coordinates have literally the same clock. Their physical
discarded subspace and discarded operator are exactly
unchanged: \(\ker\pi'=U_r,\ I-E'\pi'=I-E\pi\).
Moreover
\[
        \pi' N E'=S_0N'S_0^{-1}
\]
is still lower triangular. Thus the proof may use true
causal reverse moments in this new basis. It does **not**
set a physical raw amplitude to zero, infer a literal
clean diagonal there, or delete any actual input correction.

## 2. Check of scalar order labels and payment

The two low prefix hypotheses only invoke original physical
forward rows. If neither \(a\) nor \(b\) equals \(\theta\),
\(a\ne\theta\) and the actual second multiplier has
value \(\theta(\theta-a)Q(\theta)\ne0\) on every unmasked
pole row. Hence all pole pivots are strictly **after** \(b\)
in forward order. The two actual forward cofactor contacts
\(a,b\) are therefore still the last two proper labels in
the reverse scalar census. If \(a=\theta\), the first
strict cut guarantees no earlier unmasked pole row:
then the earliest amplitude is its literal clean zero
and the normalized ordinary entry stays there.
If \(b=\theta\), the second strict cut guarantees the same
fact at the actual \(b\)-clean. In both cases the scalar
order correspondence used by the one-missing-ratio
proof is unchanged. These are all possibilities.

The first two forward commutator refunds therefore fix the
same projective quartic cofactor as before.
In matched \(M_4=U_r\) the projected discarded advances remain
in \(W\mathcal P_1\). In the unmatched case they have the same
decomposition \(\nu d+\varepsilon e_{\rm loc}\) as before
because \(E'\pi'=E\pi\). Away from the pole, all nonclean
ordinary rows are in \(\mathbb R d\) by the true \(bv,bH\)
support, so the only possible effective non-\(d\) correction
clock is fixed, including \(\theta\) itself but not the literal
terminal 1. Thus its reflected erasure \(u\) still lies in
\(\{1,y_1,\ldots,y_6\}\). All scalar nodal and mixed sweeps
in the one-missing-ratio theorem are in the true projected
bands and need only the new causal ordering of the sole
ordinary pole coordinate, not a literal clean input there.

Consequently the exact fixed and finite-\(z\) Sylvester tests
of that theorem exclude the entire present chart.
In particular this closes the chronology where an active
proper pole first appears after the second literal proper
clean, whether there is a later literal clean at that pole
or not. It does not address a pole that interrupts either
of the two actual cuts.

~~~sh
bash replay.sh
lean -j1 PoleConjugation.lean
sha256sum -c SHA256SUMS
~~~

The stock module checks the elementary nonzero ordinary
pivot and both cleared signed moments. The no-trace-loss
conjugation, preserved chronology, grade payment, and
application of the finite replay are mathematical. The
replay byte-pins the exact two-place independent census
rather than repeating its coefficients in a new model.
