# A monomial head cannot supply the distinct live first-defect degree-six fold

Use the [actual degree-six disjoint $10+10$ fold](../dirk14-degree-six-single-branch-fold/README.md) with ten distinct individually live new clock weights, true $D_1=G\ne0$, and real ordinary order fourteen. Keep the true cofactor form $G_i=Q(X_i)/(B(X_i)L'(X_i))$, $\deg Q\le2$, the scalar degree-thirteen rule, and the true low outputs
\[
      \mathcal A p=Jp+gT(p)\quad (p\in P_5),\qquad
      \mathcal A(X^j g)=gR_j\quad (0\le j\le3).
\]
Here $g=G/w$, $J$ integrates from zero, $\deg R_j\le j+1$, $T(P_2)\subseteq P_1$, $T(P_3)\subseteq P_2$, and $T(P_4)\subseteq P_3$, $T(P_5)\subseteq P_4$. These follow from the original grade-eight rank and actual defect placements, as in the [live-first-defect reduction](../dirk14-moving-old-jacobi-disjoint-live-d1-cap/README.md). For the chronology below suppose all actual $g_i$ are live; this additional condition can be derived from a separately proved old-kernel coprimality but is not assumed to follow from the scalar weights alone.

Assume the five old functionals
\[
                      \int BpP_2,\qquad \int BJpP_1
\]
have a live pivot in degrees zero through four on $P_6$. Consequently the part of their common kernel in $P_5$ is the line of the unique monic degree-five $p_1$. Assume $e_2=\int_0^1 B X^3 p_1\ne0$. Then the first true quotient $JV+VF=kW$ on the first three distinct new clocks cannot have $k=0$. Here $V$ interpolates the first three actual heights, $W$ is their cubic hull, and $F=T(V)-R_0$ is affine. These are stated hypotheses on the exact old interface and actual chronology, not a claim about all methods.

## The ten low input columns must be independent

Take a relation $p+gq=0$ on all actual new sites with $p\in P_5$, $q\in P_3$. There is no relation with $p=0$ because $Q$ has at most two zeros, so $g$ is live at at least eight distinct sites. Pair this relation with weighted $B P_2$. The marked term cancels by the ten-site cardinal leading-coefficient identity (its numerator degree is at most $2+3+2=7$), while the scalar test is exact through degree at most $5+5+2=12$. Thus $\int B p P_2=0$. Apply the **actual** reverse matrix to the relation and pair with weighted $BP_1$: all low modified outputs are $g$ times polynomials of degree at most four, hence their cardinal terms cancel in degree at most $2+4+1=7$. The exact scalar degree is at most $5+6+1=12$, giving $\int B Jp P_1=0$. Therefore a nonzero $p$ is a nonzero multiple of $p_1$.

Now test the **same actual input relation** against weighted $BX^3$. The marked numerator has degree at most $2+3+3=8$, and the scalar degree is exactly within $5+5+3=13$. This forces $\int B X^3 p_1=0$, contradicting the guarded $e_2$. Thus $P_5+gP_3$ has ten independent actual columns. No higher-to-lower interpolation or order-fifteen scalar rule was used in this argument.

## A k=0 head stays monomial except possibly at origin

The genuine $k=0$ equation is $JV+VF=0$, not just its values at the three sample clocks. The lowest nonzero term of $V$ forces $F(0)=0$. Every nonzero coefficient of $V$ of degree $m$ then forces $[X]F=-1/(m+1)$, so only one degree $m\in\{0,1,2\}$ is possible. Write $V=\lambda X^m$, with $\lambda\ne0$.

On the first three measured rows, $g$ is this literal monomial on every available donor. For $j=0,1$ the true scalar action on $\lambda X^{m+j}$ and the true $j$-th mark therefore give the polynomial identities
\[
                  R_j=\frac{X^{j+1}}{m+j+1}+\lambda T(X^{m+j}).
\]
At a nonzero clock this follows by dividing by the live $g=\lambda X^m$; an origin among those rows can only have $m=0$ and the same formula holds directly. It is an identity by the degrees at most one and two and the three distinct contacts.

Let $\Delta=g-\lambda X^m$. At a first departure with nonzero clock $x$ and no previous departure, the vectors $\Delta$ and $X\Delta$ are nonzero only on the candidate self among its available donors. By the two true identities their outputs are $\Delta_i x/(m+1)$ and $\Delta_i x^2/(m+2)$, respectively. Thus the self coefficient would have to be both $x/(m+1)$ and $x/(m+2)$, impossible.

There can be a departure at the unique origin instead. If that happens it is after the first three clocks, which were all nonzero. On this actual origin row the input $X^2\Delta$ is zero on both older donors and self, so the actual degree-$(m+2)$ scalar read and second padded mark force
$R_2(0)=\lambda T(X^{m+2})(0)$, because the origin height is live. At the original three nonzero rows, the same monomial comparison gives
\[
                   R_2=\frac{X^3}{m+3}+\lambda T(X^{m+2})
\]
on those sites. Together with origin this is now a polynomial identity, since $m+2\le4$ and both sides are in $P_3$. If there were a later first nonzero departure, $X\Delta$ and $X^2\Delta$ kill the earlier origin and every previous proper donor. Their respective true diagonal requirements would be $x/(m+2)$ and $x/(m+3)$, again impossible. If the origin never departs, the first two marks already suffice. This proof permits all legal placements of the one numerical origin and never needs a positive clock.

Consequently $g$ can differ from $\lambda X^m$ only at the unique numerical origin. The three columns $X^j g$ for $1\le j\le3$ are genuine scalar polynomial columns in $P_5$, since $m+j\le5$; only $g$ itself can supply one extra axis. Hence $P_5+gP_3$ has rank at most seven, contradicting the true ten-column rank above. This closes the $k=0$ chart in the stated disjoint live-height fold. Earlier-origin $k\ne0$ and proper $k\ne0$ have their own proofs. Repeated new clocks, zero marked heights, a vanishing $e_2$, or changes in the old interface are not excluded here.

## Replay

With Python and SymPy:

    sha256sum -c SHA256SUMS
    python3 -B replay.py | diff -u expected.txt -

The finite script checks both original self conflicts and scalar/cardinal degree budgets for each of the three monomial exponents; the universal chronology and rank proofs are above.
