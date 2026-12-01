# A genuinely active eighth reverse row and its original high mark

This exact local family extends the [literal separated seventh](../dirk14-degree-six-independent-grade-eight-seventh/README.md) at clock $x_7=5/2$ with a new, distinct physical clock $x_8=7/2$. Unlike the seventh, the eighth has a **nonzero self and a nonzero tap into the actual seventh row**. All 72 prescribed original scalar and marked reads are checked. There is also a particular exact real eighth that pays the additional original read $(\mathcal A U)_8=0$. Neither the family nor this special root comes with scalar weights, old-bank restoration, a square higher flag, or order fourteen.

## Paying the actual seventh donor and third mark

Retain the six earlier cardinals, the mark interpolants $L_j$ and the columns $A,B,C$ of the predecessor, now evaluated at $w=x_8$. Put $W=(w^j)_{j=0}^2$, $L=(L_j(w))_{j=0}^2$, and let $\delta_j=x_7^j h_7-L_j(x_7)$ be the true input discrepancy at the separately constructed seventh row. In particular $\delta_2\ne0$ for the original twice-padded mark. With seventh tap $c$, self $d$ and proposed eighth heights $h,u$, the first six taps are
\[
 a_i=J\ell_i(w)+hK_5(\ell_i)(w)+u[X^5]\ell_i
                       -c\,\ell_i(x_7)-d\,\ell_i(w).
\]
This preserves all six scalar laws while the original marks become
\[
             (A+dW)h+B u+C-dL+c\delta=0.
\]
Their actual augmented determinant is
\[
       d^2 D_2(w)+c\,\det(A+dW,B,\delta),
 \qquad
 D_2(w)=\frac{(\sqrt{241}-11)\,w(w-1)(w-2)(w-3)(w-3/2)(w-4)}{1000}.
\]
Thus the real chronological tap $c$ is fixed by this equation for any given $d$ with live donor pivot. It is not a passive extension of the preceding six-donor curve. With that actual tap, the first two original marked rows solve for $h,u$; the third original marked equation is checked too. The replay then constructs the literal eight physical rows and checks all 72 outputs as rational-function identities in $d$ over $\mathbb Q(\sqrt{241})$.

On the entire closed interval $[-1/2,-1/3]$ the two pivots, $c,d,h,u$ and the literal row denominators are nonzero. The actual input profiles $(1,X,\ldots,X^5,h,U)$ are independent on the eight physical rows. To see this, eliminate their first six scalar cardinal coordinates. The determinant of the two remaining $h,U$ columns on rows seven and eight is
\[
 (h_7-L_0(x_7))(u-L_U(w))-
      (h-L_0(w))(u_7-L_U(x_7)),
\]
where $L_U$ interpolates the first six physical $U$ inputs. Its numerator and denominator have strict uniform signs. This verifies a genuine new usable donor profile rather than merely adding a node to the scalar bank.

## An optional exact original higher read

Recompute $\mathcal A U$ by direct multiplication of the literal eight-row matrix with its actual $U$ column. At the new row its value is exactly
\[
 J L_U(w)+hK_5(L_U)(w)+u[X^5] L_U
     +c(u_7-L_U(x_7))+d(u-L_U(w)).
\]
In particular its new seventh-donor contribution is not identically zero. The total is a nonvanishing affine-denominator factor times the cubic
\[
 f(d)=d^3-\left(\frac{23}{20}+\frac{7\sqrt{241}}{120}\right)d^2
       +\left(-\frac{1523}{60}+\frac{49\sqrt{241}}{30}\right)d
       +\frac{2387}{300}-\frac{49\sqrt{241}}{100}.
\]
The replay gives exact opposite endpoint signs for $f$ and strictly positive derivative over the closed bracket. The signs throughout use exact Bernstein coefficients and positive-square-root comparisons in the quadratic field. Thus the unique root in $(-1/2,-1/3)$ selects a literal live real eighth with $(\mathcal A U)_8=0$. This is an optional local target, not a necessary higher-order condition offered as complete.

At that root the **vector** $\mathcal A U$ is itself independent of $hP_3+\mathbb R U$ on the original eight rows. It vanishes on the first four distinct proper clocks where $h$ is nonzero. Therefore a relation $\mathcal A U=hP+\lambda U$ would have $P=0$. At the sixth it is the nonzero actual $d_6 U_6$, forcing $\lambda\ne0$, while at the new eighth it is zero with $U_8\ne0$. This is a separate genuine high profile that must be accounted for by any proposed full-fold attachment.

## Replay

With Python and SymPy:

    sha256sum -c SHA256SUMS
    python3 -B replay.py | diff -u expected.txt -

The seven- and six-row predecessors are rerun by the source. No floating arithmetic or fitted value of the cubic root is used.
