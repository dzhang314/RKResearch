# Fixed opposite old bank cannot attach either true fifth-delayed eighth

This is a **finite fixed-data scalar exclusion**, not a veto of
the fifth-delay chronology with moving old or late data. Keep
both actual eighth embeddings of the
[fifth-delayed prefix](../dirk14-null-restore-fifth-delay-eight/README.md)
and the exact $r_{\rm old}=249/1000$ **opposite** old branch
from the
[six-scale old inlet](../dirk14-eight-old-quartic-opposite-a/README.md).
Its six strict positive physical scales exhaust the old
orientation equation for this $a$. Both exact old dirty
eighth roots have the same $a$ and scalar copies, so the
following scalar obstruction applies to either. The independently
verified physical eight-row prefix is unaffected.

## True six-site cofactor bank and its moment degree

The five separated proper late stages plus the numerical
repeat $1$ give **six** distinct nonzero normalized labels
$Y_i$. At each use its true height $h_i$; at the repeat
this is half the nonzero physical second height: the two
physical scalar shares must agree in the stated local-$G$
flag, to cancel the equal and opposite actual $g$ values.
Set $X_i=\eta Y_i$ with $\eta\ne0$,
$E_6(X)=\prod_i(X-X_i)$, and
$W=X(X-1)(X-X_b)(X-X_*)$ with the true old and null clocks.
The remaining three proper numerical sites have monic
hull $L_3$. The all-distinct numerical scalar hull
$\Omega=W E_6 L_3$ has degree thirteen.

With the constant cofactor $U=\eta^3\alpha$, the six
actual matches are $M_\Omega(X_i)=X_i U/h_i$ where
$M_\Omega$ is the true cardinal numerator. By interpolation
on those six labels and by the extra condition
$\int\Omega=0$, the moment equations are equivalently
\[
 \int_0^1 W L_3 X^j\,dX
   =\beta\eta^j m_j,\qquad
 m_j=\sum_i\frac{Y_i^{j+1}}{h_i E_Y'(Y_i)},\qquad
 0\le j\le6,\quad \beta=\alpha/\eta .
\]
Here $E_Y$ is the normalized six-label proper hull. The
factor $\alpha/\eta$ matters: the six-label derivative
in physical units has factor $\eta^5$, whereas
$X_iU=\eta^4Y_i\alpha$. The first six moments come
from the six cardinal polynomials; in the seventh,
the sum for $E_6$ is zero so the equation is exactly
$\int W L_3 E_6=0$. In particular the tested first six
moments are necessary before any later causal pivot.

This smaller scalar solve does not use the potential
Lobatto collapse of the previous monic quartic. At the
all-zero $C_j$ limit below, the everywhere-real monic
polynomial $B L_0$ would have degree five and be
orthogonal under $X(1-X)$ to all $P_6$, impossible by
testing its own square. No claim is made that the
individual first pivot is live for arbitrary different
old data.

## Exact degree-four and degree-five resultant

At each of the six actual fixed $s$, the three lowest
moments give an invertible signed $3\times3$ Gram solve
for the coefficients of the monic cubic, affine in
$\beta$. For $j=3,4,5,6$, the remaining equations read
$\beta A_j(\eta)=C_j$. The chosen actual $C_3$ is
strictly nonzero for each $s$. A simultaneous solution
would satisfy
\[
 C_4 A_3(\eta)-C_3 A_4(\eta)=
 C_5 A_3(\eta)-C_3 A_5(\eta)=0.
\]
No division through a possible $A_3(\eta)$ zero is used
in deriving this necessary condition. The two polynomials
have live leading coefficients and exact degrees four
and five on all twelve combinations. The replay
certifies the original $9\times9$ Sylvester determinant
strictly nonzero, using the checked real embeddings, not
rounded weights or numerical roots. Its signs, in the
scale order of the earlier six-scale packet, are:

| Old scale | Larger-magnitude eighth height | Smaller-magnitude eighth height |
| --- | --- | --- |
| 1 | negative | positive |
| 2 | positive | positive |
| 3 | negative | positive |
| 4 | negative | positive |
| 5 | negative | positive |
| 6 | negative | negative |

Thus there is no common complex scale $\eta$, hence no
legal nonzero real scale or amplitude, for these particular
fixed literal late rows and old $r_{\rm old}$. No assumptions
about the unused cubic roots or later physical positioning
are needed. A genuinely moved earlier fourth proper $v$
changes the actual rows, heights and moment polynomials
and is not covered, nor are changed old banks, cofactor
conditions or different real stage constructions.

## Replay

SymPy and python-flint. Both exact original old/late
source manifests are checked before use.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 python3 -B replay.py | diff -u expected.txt -
