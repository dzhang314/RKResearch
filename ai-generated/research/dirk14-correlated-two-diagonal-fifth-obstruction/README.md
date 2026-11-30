# The two-diagonal correlated entrance cannot reach a fifth live site

This is an exact scoped chronological obstruction for the
[two-diagonal then genuine third/fourth reverse entrance](../dirk14-correlated-restore-constant-cofactor-four/README.md).
It closes all separated real fifth clocks of nonzero height
in that **regular** entrance, not merely the frozen numerical
arrangement and not an unrestricted width-20 construction.
It does not assume the residual \(U\) used in eliminating
the fifth height is invertible. A different second row, a
repeated clock, or an early pole is outside the result.

## Actual third and fourth data

Use the normalized reverse scalar/marked equations
\[
 \widehat A X^j=JX^j+hT_j,\quad T_0=0,\ T_1=1,\quad
       \deg T_j\le j-1\ (j\ge1),\qquad
 \widehat A(X^j h)=hR_j,\quad \deg R_j\le j+1 ,
\]
where \(J\) is the primitive from \(0\) in \(X\).
Use the first two nonzero distinct diagonal rows at \(A,B\),
their genuine third \(C\) with self \(C/3\), and their
regular nonpolar fourth
\[
 D=2Cp/(6p-Cs),\qquad s=A+B,\quad p=AB .
\]
The exact \(h_C,h_D\) and the actual \(T_2,T_3,R_0,R_1\)
are the fourth predecessor's formulas. In this result all
four labels are distinct and nonzero, the four \(h\) values
are live, and all displayed divisors are assumed live,
including \(s,6p-Cs,4C-3s,-Cs+4p,-2Cs+9p,-4Cp-Cs^2+7ps\).
These guards hold at the moving four-row fixture.

Set \(\ell=(X-A)(X-B)\), \(M_3=(X-C)\ell\) and
\(M_4=(X-D)M_3\). Write \(H_2\) for the actual height
interpolant on the first three sites, and
\(H=H_2+(h_D-H_2(D))M_3/M_3(D)\) for the latter
interpolant through all four sites. These are defined using
only separated-physical-row pivots, not an unknown fifth
amplitude.

Calibrate \(T_4-(8/5)X^3\) and \(R_2-X^3\) from their true
outputs at \(C,D\). Each vanishes on the first two diagonal
rows, so it has the form \(\ell\) times an affine polynomial.
At \(C\), the actual inputs \(X^4\) and \(X^2H_2\) are
reduced modulo \(M_3\), and at \(D\) their counterparts
\(X^4,X^2H\) modulo \(M_4\). Their action is therefore
known from the earlier scalar reads on the true available
rows. This directly defines the real \(T_4,R_2\), rather
than fitting targets at a fifth row.

## Two true fifth equations, no pole division

Let \(x\) be the proposed fifth clock, with height \(h\)
and self tap \(d_x\). Use \(\mathcal T\) with
\(T_0,\ldots,T_4\) as just calibrated. Write
\(X^2H=M_4 q+r\) with \(\deg r\le4\). Set
\[
 V_0=R_0-\mathcal T H,\quad
 V_1=R_1-\mathcal T(XH),\quad
 V_2=R_2-\mathcal T r .
\]
Every earlier donor agrees with its respective marked
representative, so the three true marked balances are
\[
 \begin{split}
  hV_0-JH&=d_x(h-H),\\
  hV_1-J(XH)&=d_x x(h-H),\\
  hV_2-Jr&=d_x\{x^2(h-H)+M_4 q\}.
 \end{split}
\]
All polynomials in a row are evaluated at its own clock.
The true scalar hull equation is
\(d_x M_4=JM_4+h\mathcal T M_4\).
Subtracting the first marked equation times \(x\) from the
second, and the first times \(x^2\) plus the hull times \(q\)
from the third, gives
\[
 \begin{array}{ll}
 U_1 h=W_1, & U_1=V_1-XV_0,\quad W_1=J(XH)-XJH,\\
 U_2 h=W_2, & U_2=V_2-X^2V_0-q\mathcal T M_4,\quad
              W_2=Jr-X^2JH+qJM_4 .
 \end{array}
\]
The two conditions necessarily give \(W_1U_2-W_2U_1=0\),
even at a vanishing \(U_i\). Exact rational-function
arithmetic gives
\[
 W_1U_2-W_2U_1
 =\frac{s(-Cs+6p)^3 X^2(X-D)^2 M_4(X)}
 {60(-4C+3s)(-2Cs+9p)(-Cs+4p)(-4Cp-Cs^2+7ps)} .
\]
The coefficient is live by the earned guards. There is
therefore no separated **nonzero** fifth clock at any
height, including any polar height.

## The only possible separated origin is unmarked

At \(x=0\), both \(W_i\) vanish. For \(h\ne0\), one would
need \(U_1(0)=U_2(0)=0\). With the previous live factors
removed their respective numerators are
\[
 F_1=28C^2s-108Cp-5Cs^2+15ps,\qquad
 F_2=(9s-C)p-2Cs^2.
\]
Their exact relation is
\[
  (9s-C)F_1-(-108C+15s)F_2
            =-Cs(4C-3s)(7C-5s).
\]
The first three factors are live, so simultaneous zero
would require \(C=5s/7\) and then \(p=5s^2/29\). At these
values the prior divisor \(-4Cp-Cs^2+7ps\) is zero,
contradicting the nonpolar fourth. Thus the only admissible
separated \(X=0\) has \(h=0\); the scalar reads on \(P_4\)
then force its whole physical row to be zero by the
five distinct donor columns.

In the constant-cofactor scalar attachment every late
height is live: \(h=S/(\kappa p(X-d))\) with \(S\) disjoint
from the literal late hull and nonzero scalar cofactor.
It cannot use this zero row. Hence the entire stated
regular two-diagonal entrance is closed for such a
continuation, independently of tail label permutation.
A truly non-diagonal second row is not constrained
by this proof.

## Replay

With SymPy:

    python3 -B replay.py
    sha256sum -c SHA256SUMS

The finite calculation is exact in \(\mathbb Q(s,p,C)[X]\).
It has no executable imports from the prior scalar fixture.
