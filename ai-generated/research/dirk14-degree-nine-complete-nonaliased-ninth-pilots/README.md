# Exactly three rank-preserving ninth rows with a nonsingular degree-four decoder on either fixed donor

Fix the first eight physical rows of either real [radical-clock donor](../dirk14-degree-seven-cauchy-zero-whole-pool-radical-five/README.md). Append a ninth row requiring the defect spaces through tree sizes six and seven to retain dimensions four and five, respectively. Then:

* Exactly **nine distinct real abscissae** are possible for the ninth row. Seven are abscissae already used by the first eight rows, whose seventh and eighth abscissae coincide. The other two are the exceptional abscissa from the [five-parameter construction](../dirk14-degree-nine-five-parameter-ninth-row/README.md) and a new one in `(.56433963,.56433964)`.
* Exactly **three individual rows** also make the five scalar columns of degrees zero through four and the four size-through-six defect basis columns independent. Two occur at the exceptional abscissa. The third, at the new abscissa, has diagonal in `(-.0403100,-.0403099)`. In contrast to the first two rows its cubic defect is nonzero. Each of the three has been checked against all 85 original stage profiles through size seven in each seed.

The [Hermite obstruction](../dirk14-degree-nine-rank-six-ninth-hermite-obstruction/README.md) explains why rank five matters in the disjoint, live-origin 14+6 construction. The nonsingular degree-four decoder is an **additional** condition on the ninth row here; we do not simply assume that a singular decoder is impossible for all later constructions. None of the three rows is a twenty-stage order-fourteen tableau.

## Why no new abscissa occurs on the zero-defect branch

Use the previously proved [complete equations for the ninth row](../dirk14-degree-nine-five-parameter-ninth-row/README.md). Write \(y,\sigma,H,T\) for its abscissa, diagonal and entries in the cubic and quintic primitive defect columns \(\mathbf h,\mathbf t\), respectively. Away from the exceptional abscissa \(\tau\), the first branch has \(H=T=0\). Then all defects through size seven vanish on this row. In particular its full row action annihilates the four columns
\(\mathbf h,C\mathbf h,C^2\mathbf h,\mathbf t\) spanning \(F_6\), and it integrates scalar powers of degrees zero through five.

For \(m=4,5\), let \(p_m\) be the unique cubic-or-lower scalar component of \(\mathbf c^{\odot m}\) on the eight old rows modulo \(F_6\). Set
\[
 W_m(x)\coloneqq x^m-p_m(x),\qquad B(x)\coloneqq x^2(x-c_8)^2.                              \tag{1}
\]
The old values of \(W_m\) belong to \(F_6\), whose four basis columns vanish at the new row. Its scalar moment condition therefore reduces to
\[
 \int_0^y W_m(x)\,dx=\sigma W_m(y).                                                    \tag{2}
\]
Both old anchor rows 1 and 8 are exact through size eight. Hence \(W_m(0)=W_m(c_8)=0\), and row 8 integrates \(W_m\) exactly while annihilating its old defect part. Thus its primitive from zero is \(Bf_m\) for polynomials \(f_4,f_5\) of degrees one and two. Elimination of \(\sigma\) from (2) yields
\[
 B(y)^2\bigl(f_4f'_5-f_5f'_4\bigr)(y)=0.                                             \tag{3}
\]
The quadratic factor has discriminant strictly between \(-0.00005804\) and \(-0.00005802\) in both seeds. Only the previously used abscissae \(0,c_8\) remain. On either one the nine decoder columns agree with those of the corresponding old clean row in that coordinate; the decoder is singular.

## Why only one new abscissa remains on the nonzero-defect branch

On the second branch \(H\) is the prescribed cubic profile at \(y\), and \(T=p(y)H/(y-\tau)\) for the known cubic \(p\). After the old seven-by-seven solve, the three remaining equations are affine in \(\sigma\) and the coefficient of old stage six. Clear \(y-\tau\) as in the five-parameter construction. The determinant of the three augmented columns is a polynomial of **exact degree fourteen**, and its free-coefficient column vanishes at \(\tau\).

At any of the six distinct old nonclean abscissae \(r=c_i\), \(2\le i\le7\), this branch has exactly the old \(H,T\) entries. Duplicate old row \(i\) at row 9; move any real amount \(\sigma\) from its tap on old row \(i\) to the new diagonal. Induction on the tree shows that the new row still has the same original stage profile as row \(i\) on every tree. Consequently the affine three-equation system at \(r\) contains an entire line of solutions with distinct diagonals. Its augmented matrix has rank at most one. The determinant and its derivative therefore both vanish there: each term in the first derivative differentiates only one column, leaving two dependent columns. The six old abscissae are distinct from \(\tau\).

This proves, as an exact polynomial divisibility rather than a small numerical remainder, that all but a linear factor of the determinant is accounted for by
\[
 (y-\tau)\prod_{i=2}^7(y-c_i)^2.                                                      \tag{4}
\]
The replay encloses the unique root of the linear quotient strictly between 0.56433963 and 0.56433964, separated from every old clock and \(\tau\). The first two affine equations there have a two-by-two coefficient determinant of absolute value greater than \(2\cdot10^{-9}\). They determine one real row uniquely, and the third equation follows *exactly* from the vanishing augmented determinant. Together with the two pointwise defect identities, this is sufficient for rank five. Direct recursion on the 85 original trees independently replays their required decompositions. The physical nine-by-nine decoder determinant has absolute value greater than \(3\cdot10^{-19}\).

At any old abscissa on this branch, prescribed \(H,T\) and all scalar columns agree with the corresponding old nonclean row; the nine-by-nine decoder is singular, whether or not that physical row agrees in higher grades. Conversely a duplicate is always possible, including the zero and last clean rows on the first branch. At the exceptional abscissa the [earlier two-root calculation](../dirk14-degree-nine-five-parameter-ninth-row/README.md) already proves there are exactly two rows, both with nonsingular decoders. This gives both counts asserted above. No equality between the rounded new abscissae in the two real seeds is needed.

## Replay

This is a proof with certified real-ball sign and separation checks, not a Lean formalization. Equalities and multiplicities follow from the identities above and the preceding pinned construction; containment of zero in a ball is not used as a proof of equality.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
