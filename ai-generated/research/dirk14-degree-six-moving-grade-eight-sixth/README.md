# The separated seventh identity survives a truly moving sixth

This is an exact local **moving grade-eight six-row head** extending the [fixed literal head](../dirk14-degree-six-independent-grade-eight-head/README.md). The original next separated self again vanishes in its regular chart, without freezing the sixth clock. The six original dilation residuals have exact quadratic transformed tests in the new seventh clock. No simultaneous old matching, scalar weights, or DIRK order is claimed.

## Actual sixth row with both original low marks

Fix the first five actual reverse rows at $0,1,2,3,3/2$, and their actual $h$ values and calibrated $T_3,T_4,T_5,R_0,R_1,R_2$. Let the normalized sixth clock be $v$, different from those five, with true height $h$. Write $C_5$ for the earlier hull and $L_j^0$ for the degree-four interpolation of the original $X^j h$ inputs. For $j=0,1,2$ put
\[
       \delta_j=v^j h-L_j^0(v).
\]
On the earlier degree-four scalar cardinals the new taps are $J\ell(v)+hK(\ell)(v)-d_6\ell(v)$, followed by its actual self $d_6$. The two original low mark residuals are $E_j+d_6\delta_j$, where $E_j=J L_j^0(v)+h(K(L_j^0)-R_j)(v)$. With $\delta_0\ne0$, solve the actual $d_6=-E_0/\delta_0$ and impose
\[
                         q(v,h)=E_1\delta_0-E_0\delta_1=0.
\]
This is the true quadratic in the moving height, not a fitted relation after projection.

The actual sixth normalized $U$ value and the original twice-padded mark surplus are $U_n/\delta_0$ and $V_n/\delta_0$, with
\[
\begin{split}
U_n &= (J[X^5-C_5](v)+h(K(X^5-C_5)-T_5)(v)-v^6/6)
                                      \delta_0-E_0 C_5(v),\\
V_n &= (J L_2^0(v)+h(K(L_2^0)-R_2)(v))\delta_0-E_0\delta_2 .
\end{split}
\]
These are the actual scalar fifth power and original marked input after the known-cardinal substitution. Both vanish at the earlier rows before this independent birth, in their respective true surplus profiles. If both numerators are live, $U$ is genuinely independent at the new row and $\mu=V_n/U_n$ is the coefficient of its actual marked companion. The root at $v=4$ is simple in $h$ and its leading quadratic coefficient and all displayed guards are checked live; therefore the same chosen real sixth continues on a genuine open clock interval there. The identity below is not limited to the $v=4$ point.

## A factored original seventh determinant

Interpolate the first six true inputs via $L_j=L_j^0+\delta_j C_5/C_5(v)$, and retain all six scalar and three true marked target laws. Multiply the original marked height, constant and self columns by $C_5(v)$; on the independent-height column additionally multiply by $U_n$. Denote the resulting columns by $A^*,C^*,L^*,W^*,B^*$, so the original augmented determinant at new self $d_7$ is a live scalar multiple of
\[
                   \det(A^*+d_7 W^*,B^*,C^*-d_7 L^*).
\]
The exact polynomial pseudo-remainders of its constant term and linear self term modulo $q$ are both zero. This proves their true vanishing whenever the leading quadratic coefficient is nonzero, as in the regular real chart. The exact quadratic coefficient is a scalar depending on $(v,h)$ times $C_5(w)(w-v)$; the scalar is live at $v=4$. Thus whenever that scalar and the chronological separation are guarded, an actual seventh has $d_7=0$. This derivation uses the moving literal sixth row and its genuine $U$ and marked companion, not a passive assumption.

## Moving input relations without collision factors

Write
\[
\Delta=A^*_0B^*_1-A^*_1B^*_0,\quad
H_n=-C^*_0B^*_1+C^*_1B^*_0,\quad
V_0=-A^*_0 C^*_1+A^*_1 C^*_0 .
\]
At the passive seventh its true $h,u$ are $H_n/\Delta,U_n V_0/\Delta$ when the two-mark pivot is live. The third actual mark is consistent by the proved augmented determinant.

For a monomial $X^k$, $1\le k\le6$, use the four first live proper heights to interpolate the cubic $Q_k$ with $Q_k(X_i)=-X_i^k/h_i$. The sixth fixes the true $U$ coefficient $-(v^k+h Q_k(v))\delta_0/U_n$. Thus the actual passive seventh kernel residual, after multiplying by $\Delta$, is
\[
 w^k\Delta+Q_k(w)H_n-(v^k+hQ_k(v))\delta_0 V_0 .
\]
In this expression the two $U_n$ factors cancel; no division by a nearly zero surplus is needed to form the polynomial. Its exact quotient by $C_5(w)(w-v)$ has degree at most two. The omitted remainder has zero polynomial pseudo-remainder modulo the true sixth quadratic. The replay computes all six quotient polynomials and checks these identities over the rationals in the two moving variables. They give exact finite tests for any desired old input polynomial under dilation, once actual height, chronology and true pivot guards are retained. They are not an existence proof for a common root of several old relations.

## Replay

With Python and SymPy:

    sha256sum -c SHA256SUMS
    python3 -B replay.py | diff -u expected.txt -

Only the published fixed six-row calibration is executable dependency. Both moving identities and the quotient replay are exact symbolic algebra, with the real branch ingress justified at the exact $v=4$ specialization.
