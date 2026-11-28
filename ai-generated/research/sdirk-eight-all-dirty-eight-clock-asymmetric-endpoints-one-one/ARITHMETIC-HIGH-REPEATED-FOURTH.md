# The high singular arithmetic curve cannot repeat its own doubled clock at either physical fourth

**Result (2026-11-28).** On the [high \(W(p,q)=0\) singular arithmetic branch](ARITHMETIC-DISTINCT-AXIS-EQUAL-WIDTH.md), neither chronological fourth can use the doubled label already seen in its own literal first three rows. The forward fourth cannot repeat its first clock; the reflected fourth cannot repeat the second clock in A2 or the third clock in A3. This holds over every characteristic-zero field, with no assumptions on weight signs, the aggregate mass of a double, or ordering. This does not exclude a fourth at another doubled clock or a new singleton.

## Actual fourth, not an interpolation ansatz

Use the [exact prefix rule](../clock-localized-tail/tied-stage-floor/EXACT-PREFIX-DIAGONAL-RECONSTRUCTION.md#proof-of-necessity-and-sufficiency) in local diagonal-one coordinates. All physical weights are nonzero by the [eight-clock rank chart](../sdirk-eight-all-dirty-eight-clock-rank/README.md), so the true reflected weighted tableau exists even with a canceled double. Its stages are in actual reverse physical order, its clocks are reflected, its diagonal is still one, and its residuals are a common nonzero scalar multiple of the original residuals in that order. Thus neither the placement nor the distinction of the two residuals at a doubled clock changes.

Let \(x\) be the local offset from the first clock, so the true arithmetic first three offsets are \(0,w,2w\). Their residuals are \(1/2,\kappa(w)/2,\tau(w)/2\), where
\[
 \kappa(w)=1+2w-w^2,\qquad D_0(w)=-2+w+4w^2-w^3,\qquad
 \tau(w)=-\kappa(w)(4w^3-12w^2+3w+2)/D_0(w).
\]
Let \(T_2\) interpolate these three readings and let \(J T_2\) be its polynomial primitive from \(x=-1\). Put \(\mathbf v=\mathbf g-T_2(\mathbf x)\), which is zero at the first three actual rows. The grade-two primitive congruence gives \(A\mathbf v=-J T_2(\mathbf x)+\mathbf g\odot Q_{\rm aff}(\mathbf x)\) for an affine polynomial \(Q_{\rm aff}\). The first three reads of \(A\mathbf v\) are zero by triangularity. The fourth read is \(v_4\) by the actual diagonal. This gives \((Q_{\rm aff}(x_i)-1)g_i=(J T_2-T_2)(x_i)\) at all four reads. If the fourth uses the same doubled clock as one of the known three, subtraction gives \((Q_{\rm aff}(x_i)-1)(g_4-g_i)=0\). The two physical residuals at that D are distinct, so \(Q_{\rm aff}(x_i)=1\).

The exact interpolation replay checks
\[
 Q_{\rm aff}(x)-1=\frac{\kappa f+q_0x}{3\kappa D_0},\qquad
 f=(w-2)(4w^2+w-2),\qquad q_0=w^5-6w^4+8w^3+8w^2-3w-2.
\]
It verifies the paid third value and the exact identities
\[
 \begin{aligned}
 wq_0+\kappa f&=(w-1)(w^5-9w^4+14w^3+16w^2-6w-4),\\
 2wq_0+\kappa f&=-D_0(2w^3-8w^2+w+2).
 \end{aligned}
\]
Here \(w,\kappa(w),D_0(w)\ne0\) are actual paid arithmetic guards. The lower-degree fit exclusions for the two head quadratics give \(w\ne1,2\); no additional polynomial factor is discarded. With \(z=(w-1)^{-1}\), the three resulting necessary polynomials for a repeat are:

| Actual D position in its own head | Fourth at that D forces |
|---|---|
| Forward first | \(3z^2+9z+4=0\), \(z=r\) |
| Reflected second (A2) | \(12z^5+37z^4+14z^3-12z^2-4z+1=0\), \(z=s\) |
| Reflected third (A3) | \(3z^3+9z^2+2z-2=0\), \(z=s\) |

## Exact finite-degree projection and stable fibres

Pull \(W\) back by \((p,q)=(r+s,rs)\). Resultant in the reciprocal subject to the polynomial above, retaining the other reciprocal, gives the following exact factor census. A common finite root always kills the nominal Sylvester determinant, including a leading-degree loss upstairs.

| Fourth repeats | Higher reciprocal projection | Full retained certificates \((\ell,\overline{\text{other reciprocal}},\overline z)\) |
|---|---|---|
| Forward, A2 | degree 104 and \((s+1)^2\) | \((17,14,12)\) for degree 104 |
| Forward, A3 | same | \((17,6,12)\) for degree 104 |
| Reflected A2 | degree 265 | \((13,7,9)\) |
| Reflected A3 | degree 156, linear of multiplicity three | \((19,12,7)\); \((11,10,z)\) with \(z^3+3z^2+8z+3=0\) |

The exact forward \(s=-1\) factor gives \(v=0\) and is forbidden before reduction. Every other factor in the table is verified irreducible over \(\mathbb Q\) by the exact factorization replay. For each, the selected other reciprocal is a simple root at a prime preserving the full factor degree. This gives a characteristic-zero embedding of that coefficient field into \(\mathbb Q_\ell\). The polynomial for \(z\) keeps its full nominal degree and a unit leading coefficient, making the second reciprocal integral in every selected algebraic extension. Its exact joint residue gcd with \(W(r+s,rs)\) gives the listed possible residues; it is linear except for the displayed cubic, for which the replay checks the \(h\)-polynomials in its full cubic coefficient field. This accounts for every root even if the actual tableau field is not a subfield of the reals.

At each allowed residue the replay checks \(U,V\), the affine relation \(A_h+hB_h=0\), and the actual role's original [graph, scale and trace](ARITHMETIC-HIGH-REGULAR-ROWS.md). At least one retains its full nominal \(h\)-degree and therefore makes \(h\) integral. The joint residue \(h\)-gcd is one. This obstructs every algebraic extension of the residue field. The order of \(r,s\) is recovered according to which actual fourth was repeated; there is no substitution of one arbitrarily chosen orientation from \(p,q\). No tableau guard or rank pivot is inverted at the selected primes. This projection does not assume \(B_h\ne0\); it applies directly to the high curve even before the independent slope-zero exclusion.

## Replay and native scope

Python 3, SymPy 1.14 and python-flint 0.8:

    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python check_high_repeated_fourth.py

The [core Lean scalar gates](../../lean/RKCert/Research/SDIRKEightArithmeticHighRepeatFourth.lean) prove the equal-clock fourth cancellation and all three reciprocal polynomial identities. They passed stock **4.34.1, 4.35.0, 4.36.0, and 4.37.0-rc1** with standard axioms only. The physical ingress and exact/fibre projection are source proofs with replay, not a single native rooted-order theorem. No numerical bound changes.
