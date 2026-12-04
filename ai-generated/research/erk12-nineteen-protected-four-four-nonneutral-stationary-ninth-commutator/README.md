# A ninth-stage integration-by-parts identity for the entire stationary four/four chart

**Theorem.** Work on the original real stationary nonneutral protected four/four chart of width nineteen, at order twelve. If a genuine stage column \(\mathbf z\) of grade at most four is zero on stages 1 through 7, then
\[
 [(CA-AC-A^2)\mathbf z]_i=0\quad\text{on every canonical stage }i,
 \qquad A_{98}z_8=0.
\]
In particular \(A\mathbf z\) vanishes through 9, not just through 8, and \(A^2\mathbf z\) vanishes through 10. This makes the possible nonzero ninth tap, and the scalar obstruction to a zero ninth tap, surprisingly small in each of the four remaining inlet families.

**Proof.** The [physical bank theorem](../erk12-nineteen-protected-four-four-nonneutral-stationary-three-canonical-exclusion/README.md) gives two canonical clocks among 1–7, both nonbinary raws at the distinct fixed clock \(a\) there, and fresh canonical stages 8 and 9 at \(x,y\). If \(f\) is the scalar model of \(\mathbf z\), integration by parts gives \(XJf-J(Xf)-J^2f=0\), where \(J\) is integration from zero. Thus the column in brackets is pure of grade at most six. Strict triangularity makes it zero through 8. Its canonical polynomial has the form \(pL\) with \(\deg L\le3\), where \(p=p_m/m\) is the nonzero normalized canonical cubic. The two early canonical clocks and \(x\) are three distinct zeros of \(L\), away from the roots of \(p\). The [actual two-raw calibration](../erk12-nineteen-protected-four-four-nonneutral-stationary-two-canonical-finite-nine/README.md#1-transfer-of-the-cofactor-equations-without-a-binary-hypothesis) also gives \(p(a)L(a)=\xi\cdot0=0\), with \(p(a)\ne0\). This fourth distinct zero forces \(L=0\). At stage 9 the bracket therefore reduces to \((y-x)A_{98}z_8=0\). The clocks are distinct, proving the claim.

## Nonzero ninth tap: a missing harmonic clock or the numerical origin

Use the actual fourth-grade zero-through-seven column of the [two-canonical table](../erk12-nineteen-protected-four-four-nonneutral-stationary-two-canonical-finite-nine/README.md#2-a-single-free-abscissa-parameter-in-each-physical-inlet). Let \(D_2\) have the two first canonical clocks as roots. If \(A_{98}\ne0\), its eighth read must vanish.

* In the repeated-clock families (spare sharing its sixth/seventh clock, or both later-root raws at 6,7), this is the actual scalar column with model \(D(X)=D_2(X)X(X-a)\), corrected only at the dirty site. The new canonical clock avoids \(a\) and both roots of \(D_2\), so **\(x=0\)**. Such a canonical abscissa is not automatically forbidden: it can coincide numerically with the physical origin.
* In the two distinct harmonic families, \(t=c_3=a/2\), \(h_t=X^2(a-X)/t^3\), and the known column has model \(D=X^2(X-a)^2\). Its canonical polynomial is exactly
\[
                 \frac{t^3}{m}(X-a)[p_m(X)-m h_t(X)] .
\]
Indeed this agrees with \(D\) at each of the three roots of \(p_m\), and vanishes at the two selected canonical harmonic roots and at \(a\). At \(a\) the actual zero follows from both nonbinary raws and \(D(a)=0\). The actual trace and the displayed polynomial have degree at most four and agree on these six distinct sites. Thus \(x\) must be the **unselected third harmonic root**, distinct from the selected two. A degree drop to a quadratic, or a cubic whose third root repeats one of the selected pair, precludes this branch.

In the latter families \(J^2D(e)>0\) at the earlier fixed clock \(e>0\), while the true second advance is zero through 10. Thus the earlier individually honest fixed failure cannot be physical stage 10 in **either** harmonic family, regardless of the tap. In the repeated-clock families an honest tenth requires \(J^2[D_2 X(X-a)](e)=0\), not an unconditional positivity claim.

## Zero ninth tap: an early determinant of degrees 1, 2, 3 or 5

Let the initial parameter and the spare at \(\sigma\) be as in the same table. Use its three genuine grade-five clean inputs with \(N_i=D_2(X)(X-a)X^i\), \(0\le i\le2\), and primitive models \(F_i=J(N_i-p_m q_i)\), with the quadratics rescaled to the **monic** \(p_m\). Explicitly, \(q_i(0)=N_i(0)/p_m(0)\), \(q_i(a)=0\), \(q_i(\sigma)=N_i(\sigma)/(p_m(\sigma)-m V_\sigma)\). Set \(B=J^2D\). If \(A_{98}=0\), all four corresponding grade-six columns vanish through stages 8 **and** 9: only the eighth stage could contribute to a first advance at 9. Their canonical polynomials are consequently divisible by \(D_2(X)(X-x)(X-y)\), with quotients of degree at most two. At each \(s\in\{\mu_1,\mu_2,\mu_3,a\}\), the three \(\mu_i\) being the roots of \(p_m\), the quotient evaluations are common nonzero column multiples of the scalar reads \(F_i(s), B(s)\). At \(a\) this uses the same nonzero calibration \(\xi\). Four quadratics occupy a space of dimension at most three. Therefore
\[
             \det\bigl[f(s)\bigr]_{f=F_0,F_1,F_2,B;                                      s=\mu_1,\mu_2,\mu_3,a}=0 .
\]
This condition depends only on the **early parameter**, not on \(x,y,\xi\) or the individual second raw amplitude. Direct verification gives these polynomial degrees after removing physically nonzero factors:

| Early family | Distinct possible parameter values at zero tap, per root orientation |
|---|---|
| Spare at 3; \(u\) the unselected harmonic root (counting multiplicity) | at most **1**; **none** for the separate quadratic degree drop |
| Distinct spare at 6 or 7; \(u=\sigma\) | at most **2** for each choice of the other fixed harmonic root |
| Repeated spare at 6 or 7; \(u=\sigma\) | at most **3** |
| Both later-root raws at 6,7; \(u=t\) | at most **5** |

For the first, third and fourth rows the checker constructs the determinant in \(K[u]\) and removes only powers of the root-avoidance, scale, fixed-interpolation and nonzero first-primitive guards of the two-canonical theorem. The first family's cubic is divided by its unselected factor without making it monic; its nonzero leading coefficient is a guard. Rescaling \(D_2\) or the three clean inputs by common nonzero factors does not affect the vanishing test. The quadratic degree drop is computed independently as a constant.

For the second row let \(L=(p_m-mh_t)/D_2\), of degree one, with \(\sigma L(\sigma)\ne0\). Distinctness and the genuine spare mismatch justify that division. Interpolation gives the exact alternative
\[
 q_i(X)=\frac{N_i(0)}{p_m(0)}(1-X/a)
 +\left[\frac{\sigma^{i-1}}{L(\sigma)}
        +\frac{N_i(0)}{p_m(0)a\sigma}\right]X(X-a).
\]
Thus each of the first three determinant rows is a fixed row minus a scalar multiple of the same row for \(J(p_m X(X-a))\). Multilinearity makes the determinant affine in those three scalar multipliers. Multiplying by \(\sigma L(\sigma)\) leaves a polynomial of degree at most two. The replay checks that the leading coefficient is a unit on the full fixed harmonic quadratic algebra, including **both** sheets (not just one numerical choice). All four Galois-orbit representatives cover the twenty ordered fixed-root choices by the [verified field symmetries](../erk12-nineteen-protected-four-four-nonneutral-stationary-third-raw-exclusion/README.md).

These are consequences for this original chart, not candidate methods, and not an improvement to the unrestricted real stage bound. Exact written proof and characteristic-zero computation, not native Lean. With python-flint 0.9.0:

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B check.py | diff -u check.expected.txt -
