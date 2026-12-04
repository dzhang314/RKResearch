# Finitely many possible eleventh physical clocks, including the identically zero primitive

**Theorem.** In the real nineteen-stage late-surplus full-spread
one-adjoint-escape ERK12 chart with head lengths \((2,3)\), for
each possible \((t,z,r,x)=(c_3,c_6/t,c_8/t,c_{10}/t)\)
there are **at most three** possible \(c_{11}\), each algebraic
of degree at most two over \(\mathbb Q(t,z,r,x)\).
In particular the set of complete physical clock strings
\(c_3,\ldots,c_{11}\) is finite and real algebraic.
No coprimality or nondegeneracy of the next polynomial,
nor any assumption about a later determinant, is needed.
This extends the [finite inlet](../erk12-late-surplus-two-three-finite-inlet/README.md);
it does not assert finiteness of \(c_2\), \(c_{12}\), or the full tableau.

## 1. The usual quadratic and the exceptional identity

Retain the genuinely nonconstant calibrated marker \(W_d=3\Lambda\),
\(W_n=-2X D_5(tX)\). Its root \(e\) is uniquely determined by this
inlet. At a true nonterminal clean \(W_d W=W_n\). The grade-five charge
\(g_f\) of the [true donor construction](../erk12-nineteen-protected-two-five-q-first-affine-late-charge-commutator/README.md#1-the-donor-charge-is-a-genuine-grade-five-input-with-literal-early-support)
vanishes on every physical stage through 10. Use the letter \(p\)
for its scalar polynomial model, with \(p(0)=0\) and
\(p(2)=\tau W_2\ne0\). Its clean numerical read is \(p-\tau W\).
The true grade-six advance on a clean is
\[
         (\widehat A g_f)_i=Jp(X_i)+\Psi(X_i)W_i,\qquad
         \widehat A=A/t,\quad X_i=c_i/t,
\]
where \(\Psi=C_*-(X-r)\tau-\delta D(X)\) is affine. This is a
global grade-six clean formula, not an assumption that later
donors have zero taps. On the difference of two matched dirty
rows at the same clock \(e\), its read is also \(\Psi(e)\) times
their \(W\)-difference: the scalar and five supported status
terms of this grade-six expression cancel there.

By strictness the advance is zero through 11. Hence its homogeneous
polynomial \(N=W_dJp+\Psi W_n\) vanishes on \(0,2,z,r,x\).
After dividing out these five distinct factors the remainder
polynomial \(\Upsilon\) has degree at most two. Its coefficients
lie in \(\mathbb Q(t,z,r,x)\): the actual \(M_r,M_x\) used for
\(\tau,\delta\) are obtained from the two regular scalar fits;
no shared marker value has been inverted. If \(N\not\equiv0\),
every new clean stage 11 has normalized clock among the at most two
roots of \(\Upsilon\). By the [rigid physical census](../erk12-late-surplus-two-three-rigid-final-seven/README.md),
if stage 11 instead duplicates an earlier clean label or is dirty
it can only be at an active shared root; its clock is then \(te\).
This gives the bound of three including that possible previous root.

It remains to handle \(N\equiv0\), where a polynomial-root count
would be invalid. In the coprime case \(N\) cannot vanish identically
by the [two-anchor argument](../erk12-nineteen-protected-two-five-q-first-affine-paid-contact/README.md#1-the-actual-homogeneous-marker-is-never-identically-zero).
Thus \(te=\xi\) is shared and \(\overline W=W_n/W_d\) after
polynomial division is a degree-five polynomial with
\(\overline W(e)\ne0\). If \(N\equiv0\), then
\(Jp=-\Psi\overline W\). We need the [elementary zero-at-the-origin
test](../erk12-nineteen-protected-two-five-active-shared-q-first-twelve-thirteen/README.md#1-actual-compensated-inputs-and-a-useful-polynomial-degree-test):
the coefficient of \(X\) in \(W_d Jp+\Psi W_n\) gives
\(\Psi(0)=0\), as \(Jp\) has a double zero at zero and
\(D_5(0)=-1\). Since \(p\ne0\), \(\Psi\) is a nonzero multiple
of \(X\). If \(e=0\), \(\Psi\overline W\) would have only a
simple zero there. Thus \(e\ne0\) and \(\Psi(e)\ne0\). On every
clean at this shared clock the true advance is now precisely
\(\Psi(e)[W_i-\overline W(e)]\).

## 2. If the polynomial vanishes identically, the true advance does not

We claim that under \(N\equiv0\) some actual read of the advance
at the shared clock among physical 1–12 is nonzero. The exact
early budget of the [rigid final seven](../erk12-late-surplus-two-three-rigid-final-seven/README.md)
is essential. The following comparisons use \(w_*=F'(\xi)/Q'(\xi)\)
and the unnormalized \(w\); the normalized \(W_i,\overline W(e)\)
differ from \(w_i,w_*\) by the same nonzero scalar.

* For an **inactive** shared root the one early clean at \(\xi\)
  has \(w_i=0\ne w_*\).
* At an **active unmarked** shared root, both earlier clean
  representatives have different head values, so one differs
  from \(w_*\).
* At an active shared \(\xi\) equal to the reverse half or
  either newly scored clock, let \(\gamma=Y_\xi^2(Y_\xi-2)/4\ne0\)
  in the reflected normalization. Every physical occurrence of
  \(\xi\) from 13 through 19 has \(g=\gamma B\), now writing \(g\)
  for the **backward** head, not the forward charge \(g_f\).
  The true [shared-root weighted and unweighted pools](../erk12-late-surplus-two-three-shared-clean-pools/README.md#3-an-active-shared-root-needs-two-genuinely-different-clean-measurements)
  imply, summing over **clean** positions at this clock,
  \[
           \sum(g_i-\gamma B_i)(w_i-w_*)=\gamma w_*\omega_\xi\ne0 .
  \]
  The unique early clean at \(\xi\) must therefore differ from
  \(w_*\), not only have a different unweighted score ratio.
* At the **active doubled** shared clock the signed residual in
  the rigid census gives either a unique early clean with
  \(w_i-w_*\ne0\), or a pair of earlier dirty representatives
  of one status with unequal \(w\)-values. In the latter case
  the two genuine advances differ by \(\Psi(e)\Delta W\ne0\).

This proves the claim. But \(\widehat A g_f\) is already zero at
each physical coordinate through 11. Accordingly in the identically
zero case
\[
            c_{12}=\xi,\qquad
            (\widehat A g_f)_{12}=\widehat A_{12,11}(g_f)_{11}\ne0.
\]
No division by a possibly zero contact at the new clean was used.

## 3. One line of pure seventh-grade columns controls the eleventh clock

If \(c_{11}=\xi\) or \(c_{11}=tx\), its normalized clock is known;
in fact an early duplicate of \(x\) is possible only at the shared
root by the rigid census. Otherwise physical 11 is clean, at a
new \(y=c_{11}/t\) distinct from \(e,x,0,2,z,r\).
For any grade-five input, the normalized operator
\(\mathcal R=\widehat A^2+\widehat A\widehat C-\widehat C\widehat A\)
produces a pure member of \(F_7\), by \(J^2+JX-XJ=0\).
This space has dimension ten. The five early dirty indicators
and the [four independent early clean probes](../erk12-late-surplus-two-three-four-probe-determinant/README.md)
show that its subspace zero through 10 has dimension **at most one**.
We do not discard that line or claim that all such commutators
vanish.

Both \(\mathcal R g_f\) and \(\mathcal R U_E\) belong to this line,
where the genuine grade-five column \(U_E\) is zero through 9 with
tenth read \(E(x)\ne0\). The first is actually zero through 11
and its twelfth read is
\[
        (\mathcal R g_f)_{12}=(y-e)(\widehat A g_f)_{12}\ne0 .
\]
Thus \(\mathcal R U_E\), being proportional to it, is zero at
11. The entry in question is
\((x-y)\widehat A_{11,10} E(x)\), so the literal tap
\(\widehat A_{11,10}=0\). This reduces the possible input
clocks of physical 11 to the same original donors as physical 10:
the dirty 8 and clean 9 at \(r\) are still distinct. Consequently
the [same actual early quadratic](../erk12-nineteen-protected-two-five-q-first-affine-three-root-exit/README.md#2-the-same-actual-quadratic-holds-at-physical-10-11-and-12)
\(A_2(z,r,Y)\) vanishes at both \(x\) and \(y\).
Its nonidentity follows from its two original anchor readings,
as in the finite-inlet proof; neither a leading coefficient
nor \(D(y)\) is presumed nonzero. Hence if \(y\ne x\) it must
be the other root. The only possibilities in the identically
zero case are the shared root or this second actually present
root. This proves the finite algebraic conclusion.

The test below checks the shared weighted identity, the one-
dimensional commutator mechanism, the root-degree bounds and
the exact feature and slot counts independently. This is a
written scoped proof with an exact arithmetic replay, not
a new unrestricted floor or a native Lean theorem.
