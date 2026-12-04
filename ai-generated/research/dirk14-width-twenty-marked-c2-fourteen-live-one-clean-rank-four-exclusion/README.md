# Fourteen dirty labels with one actual clean row cannot have fifth pure rank four

**Scope.** In the real width-20 order-14 marked \(C(2)\) chart \(c_s=1,\ b_s\ne0,\ e_6=13,\ e_7=15,\ e_{11}=19\), assume fourteen distinct dirty labels, **one** nonterminal clean weight, and \(f_5=4\). Both the clean-origin and the proper-clean configurations are impossible. The same one-clean chart at \(f_5=3\) remains open.

The [terminal contrast](../dirk14-width-twenty-marked-live-q-label-cap/README.md) gives \(F_5\subset K\) because at most two distinct clean clocks occur including the terminal. Hence fourteen dirty rows, one clean and at least four ghosts use all nineteen nonterminal slots. The dirty labels are singleton, \(F_5=K\) is the four literal axes, and \(F_6=K+\mathbf w\mathcal P_1(c)\), \(F_7=K+\mathbf w\mathcal P_2(c)\). Indeed the maximal clock-invariant part of \(F_6\) is \(K\): localize by clock, use the actual clean zero of every \(F_6\) vector and the true \(q\)-annihilation of a dirty singleton. The unit pure advance gives the head band. All these statements use original ranks, with the normalized terminal column zero as in the cap.

Cancel the four literal masks in grade five and higher. Equivalently the principal unmasked nonterminal array has the same scalar-affine, scalar-quadratic and commutator bounds as in the [fifth-rank-four proof](../dirk14-width-twenty-marked-c2-fifteen-live-rank-four-exclusion/README.md); the bounds hold with the clean rows retained because the head and all pure data through grade seven vanish there, while the scalar comparisons below use their actual chronology. Any terminal value is irrelevant on this earlier restriction. The first three proper dirty heads are nonzero by the same three-primitive detector as long as no proper clean precedes them. An additional numeric zero is harmless in those scalar detectors, whose polynomial inputs all vanish at zero.

## 1. The clean row is the actual origin

Then its exact cardinal of degree six is \(D(x)/D(0)\), where \(D=L_7'\). On dirty rows this cardinal is a multiple of the head by an affine polynomial, by the genuine retained \(E_6\) decomposition. In particular any additional *dirty* clock zero has nonzero head.

Let \(a,b,c\) be the first three proper dirty clocks and \(d,e\) the fourth and fifth. The two affine data for \(p=x(x-a)(x-b)(x-c)\) and \(xp\) are linearly independent on the first three by the same four-double-root proof. If the extra dirty zero occurred before \(d\), both actual scalar inputs and their \(A\)-images in the principal array would be zero at that row, so both affines would vanish at zero. This is impossible. The first-four arithmetic of the rank-four proof therefore applies, forcing in its normalized coordinates
\[
      V=x^3-x^2+tx-\frac{t^2}{9(1-2t)},\qquad
                  d=\frac{t}{12t-3},\qquad t\ne0 .
\]
Use the same normalization \(\mathbf w=x^2F_0\) at the first four proper dirties, with \(F_0=x^{-2}J[xV]\). Put \(p_4=x(x-d)V\). The actual affine multiplier for \(Jp_4\) on the first four dirties and any subsequent row where its numerical \(A\)-image is zero is
\[
        \ell_4(x)
         =\frac{10(3t-1)}{3(16t-5)} x
           -\frac{2t(22t-7)}{9(4t-1)(16t-5)} .
\]
It is determined already by the three nonzero initial heads. If the extra dirty zero comes between \(d\) and \(e\), the \(p_4\) input vanishes through it, so the head there forces \(\ell_4(0)=0\). This would give \(t=7/22\), for which the discriminant of \(V\) is \(-49/3066624<0\), impossible for the real first three distinct clocks.

Thus there is no extra dirty zero before the fifth proper dirty. All the actual scalar and head comparisons of the fifth-rank-four collision now hold unchanged on the actual prefix, using the clean origin value zero, and they force \(e=d\), contradiction.

## 2. The clean row is proper

Let its actual clock be \(r\in(0,1)\), one of the six fixed proper Lobatto roots. The actual first origin is then dirty: it cannot be a ghost because its \(F_5\) evaluation is zero and every ghost axis is in \(F_5\). Its dirty label is singleton. The clean diagonal is
\[
          \delta_r=J[xD(x)/(x-r)](r)/(rD'(r))\ne0
\]
by the exact clean cardinal and the [six-root guard](../dirk14-width-twenty-marked-c2-fourteen-live-two-clean-five-before/README.md#2-the-clean-row-is-proper-explicit-scalar-tests-make-its-diagonal-nonzero-and-the-first-four-dirty-heads-are-live) (the guard itself has no two-clean premise). At least three proper dirty clocks other than \(r\) precede the proper clean: its ghost taps vanish and it integrates exactly through degree six, so \(x(x-r)\) times the square of the hull of at most two such donors would give a false zero integral. Consequently the first three proper dirty heads are live by the primitive detector.

If the proper clean follows five proper dirties, the fifth-rank-four collision already applies to that prefix. If it follows at most four, take the cleared scalar \(x\) times their monic hull, of degree at most five. Its commutator at \(r\) is zero (clean pure seventh trace), so the causal pivot \(-\delta_r^2 p(r)\) forces the clean clock to repeat an earlier proper dirty label. With three *other* proper dirty labels paid, it follows **exactly four** proper dirties. The first-four rank-four scalar comparison gives the same normalized \(V,d\) and head scale as above, since the proper clean is later than all four.

Let \(r_*\) be the normalized clock of the repeated clean row. The input \(p_4=x(x-d)V\) vanishes on all accessible scalar dirty and clean inputs at the proper clean row, after clearing \(K\), so \(Jp_4(r_*)=0\). At the earlier dirty copy its head is nonzero: its exact clean card has value one at that numerical clock and is in the dirty sixth head band. The affine scalar comparison there forces \(\ell_4(r_*)=0\), hence
\[
                 r_*=\frac{t(22t-7)}{15(4t-1)(3t-1)} .
\]
If \(r_*=d\), this forces \(t=2/7\). Otherwise \(V(r_*)=0\), and the exact identity is
\[
 V(r_*)=
 \frac{t^2(8t-3)(16t-5)(16200t^4-21023t^3+10230t^2-2211t+179)}
      {3375(2t-1)(3t-1)^3(4t-1)^3}.
\]
All ordinary denominator and endpoint factors here are guarded by the established rank-four branch. Since
\[
       \operatorname{disc}(V)=
         -\frac{t^2(3t-1)^2(16t-5)}{9(2t-1)^2}>0,
\]
\(t<5/16\), so \(t=3/8\) is also impossible. We are left with the displayed quartic in \(t\).

## 3. The actual clean cardinal cannot be affine on either normalized branch

The dirty trace of the actual clean cardinal \(xD(x)/(x-r)\), up to its nonzero normalization, equals a dirty head times an affine in the original clock. On the normalized first three proper dirties the head is \(x^2 F_0\), up to common scale, with \(F_0=x^{-2}J[xV]\). The uniform scale from normalized to actual clocks is \(s=r/r_*\). Hence the polynomial
\[
             H(x)=(sx)\,\frac{D(sx)-D(r)}{sx-r}
\]
must have residue modulo \(V\) in the span of the two residues \(x^2F_0,x^3F_0\). This only uses the three already-realized dirty clocks; it does not assume a fifth head value or an additional moment condition.

The required determinant of those three residues in the coefficient basis \(1,x,x^2\) is nonzero at every applicable algebraic pair \((t,r)\). The exact check uses primes 1237 and 1361. At each place the fixed \(D\) splits into six distinct proper roots, and the \(t\)-polynomial (either \(7t-2\) or the displayed quartic) is degree-preserving and squarefree. All normalization denominators are units in each factor. The determinant check runs over each proper \(r\) and each irreducible \(t\)-factor in its exact finite field. There are six extension-weighted checks for \(t=2/7\) and twenty-four for the quartic. The second replay instead divides \(H\) by \(x^2F_0\) modulo \(V\), with the inverse earned at every finite place; its quadratic coefficient is always nonzero.

For the lift, take the finite free product algebra over the localization of \(\mathbb Z\) at either tested prime, by the monic versions of the \(t\)-polynomial and \(D\). Each tested denominator is a unit there because its multiplication matrix is invertible modulo the prime. The calculated determinant is a unit by the same argument: its reduction is nonzero in every factor. It therefore cannot vanish under a characteristic-zero specialization to an allowed pair. This is an exact unit certificate, not a numerical scan or an assumption that the true tableau reduces at a prime. The needed affine clean cardinal is impossible in the remaining proper-clean configuration.

## Replay

Both modes check the exact contact polynomial, real discriminant guard and finite-place exclusions; the two implementations test the coefficient determinant or the equivalent modular quotient projection. These arguments settle only the one-clean fifth-rank-four chart, not the rank-three comparison or width 20.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
