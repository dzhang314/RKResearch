# The actual final scalar-and-marker frame cannot have two null taps

Let \(B(X)=X(X-1)Q_3(X)\ne0\), with \(Q_3\) of degree
at most three, and use eight physical reverse positions:
an actual origin, and seven distinct proper numerical
clocks \(x_i\) disjoint from the zeros of \(B\). Let the
individual weights \(w\) be nonzero, and at the proper
sites use their literal signed cardinal masses for the
full numerical hull \(B Q_7\), where
\(Q_7=\prod_{i=1}^7(X-x_i)\) (the actual shared origin
mass may be split). Set
\(\theta_i=1/[B(x_i)Q'_7(x_i)]\) on the proper positions
and \(\theta_0=0\).

Suppose the actual reverse matrix \(M\) has the measured
lower scalar and marker actions
\[
        D_0=D_1=0,\qquad D_2,D_3\in\theta P_2,\qquad
                  M(\theta P_2)\subseteq\theta P_3 ,
 \quad D_j=M(wX^j)-wX^{j+1}/(j+1).
\]
Then the **full physical frame** \([wP_3,\theta P_2]\)
has rank seven. In particular a final row with fixed
targets on these inputs has at most one null direction.
An early first-seven feature rank at most five is
impossible under these actual actions: adjoining the
last physical coordinate could raise it by at most one.
If the early rank is six, it must increase at the last
coordinate. A persisting relation cannot supply a second
final free tap.

This theorem has no fixed old interior labels, no
positivity assumption on individual weights, and no
earlier-label or terminal self choices. It is about the
stated marker chart, not a general width-twenty
impossibility or a proof that one final tap suffices.

## A raw feature relation would force seven moments

Write \(\omega_i=w_i/\theta_i\) at the proper sites.
The actual cardinal formula is
\(\omega_i=\int_0^1 B(Y) Q_7(Y)/(Y-x_i)\,dY\).
For any polynomial \(f\) of degree at most six this gives
\[
          \sum_{i=1}^7\omega_i f(x_i)/Q'_7(x_i)
                             =\int_0^1 B(Y)f(Y)\,dY.
\]
This is literal polynomial interpolation, valid for
signed masses.

A nontrivial relation on the **full** frame would be
\(w p+\theta q=0\) with \(p\in P_3,q\in P_2\).
The real origin weight is live and \(\theta_0=0\),
so \(p(0)=0\), and \(p\ne0\) since a nonzero \(q\)
of degree at most two cannot vanish at all seven
proper sites. Thus \(p\in XP_2\setminus0\).
On the proper coordinates \(\omega_i p(x_i)=-q(x_i)\).
Multiplying by \(X^j\) and taking the degree-six
Lagrange coefficient, for \(0\le j\le3\), yields
\[
                       \int B X^j p=0 .
\]
Both interpolations are within degree six, and
\(X^j q\) has degree at most five.

Apply the **actual** \(M\) to this zero vector.
The original scalar and marker laws give
\(wJp+\theta r=0\) with \(r\in P_3\), where
\(Jp(X)=\int_0^X p(Y)\,dY\). The same cardinal
argument now uses \(j=0,1,2\), since
\(X^j Jp\) has degree at most six and
\(X^j r\) at most five. It gives
\[
                       \int B X^j Jp=0 .
\]
These requirements use the actual linear action
of \(M\), not a fitted scalar-density condition.

## A small exact full-span certificate

Write \(Q_3(X)=\sum_{r=0}^3 q_r X^r\),
and \(m_a=\int_0^1 B(X)X^a\,dX\). The displayed
seven conditions on the three coefficients of \(p\)
are a seven-by-three matrix with rows
\[
          (m_{i+j})_{j=1}^3\quad (0\le i\le3),\qquad
          (m_{i+j+1}/(j+1))_{j=1}^3\quad (0\le i\le2).
\]
Precisely,
\(m_a=-\sum_{r=0}^3q_r/[(a+r+2)(a+r+3)]\).
Its 35 maximal minors are homogeneous cubics in the
four \(q_r\). The verifier forms their coefficients
with exact modular arithmetic at \(101\); every
rational denominator in the formula is a unit.
Their coefficient span has rank **20/20**, the
dimension of the homogeneous cubics in four
variables. Consequently the same cubic span is full
over \(\mathbb Q\): a maximal modular minor lifts
to a nonzero rational minor. If all 35 cubics
vanished at an old hull, every cubic \(q_r^3\)
would vanish, so \(Q_3=0\). This contradicts the
nonzero hull and excludes the purported relation.
This is a degree-preserving linear span certificate,
not a finite-field root count.

## Applicability to the actual strict masked-origin fold

For clarity, the marker hypotheses above are also necessary
if ordinary order fourteen were to hold in the
[strict masked-origin degree-seven fold](../dirk14-degree-seven-half-trapezoid-local-origin-order13/README.md)
with its actual \(BP_2+\mathbb R e_0\subseteq Z_8\) condition,
five literal old evaluation copies, zero sixth print and
the actual seventh decoder correction. The shape can be
changed as long as those physical conditions remain true.

For \(j\le5\), the true reflected weighted unary condition
gives \(D_j\perp Z_{13-j}\). In detail, integration by parts
uses scalar exactness through degree thirteen for the
decoder term; testing the actual pure input \(c^7\) first
kills the weighted seventh correction for each \(j\).
The ordinary comparison for any smaller admissible true
input then reduces to \(D_j\) on its residual. Pure scalar
bushes add the successive polynomial bands: from \(BP_2\)
at size eight, the residual of \(c^d\) for \(d=8,9,10,11\)
vanishes at all measured old copies and has a nonzero
leading power of degree \(d\) beyond the degree-seven
decoder. Thus \(BP_{m-5}\subseteq Z_m\) for \(8\le m\le12\).
In particular \(D_0,D_1\) are supported only at the
origin by the \(BP_6\) band, and killed there by the
true \(e_0\in Z_8\). Then \(G=D_2\) is zero at the
origin and nonzero at the first proper reverse row
(the literal trapezoid quadratic residual is
\(w x^3/6\)). Its \(BP_5\) annihilator on seven distinct
proper clocks is one-dimensional, so \(G\) is a
nonzero multiple of the actual \(\theta\).

The literal clock and unary transfers give
\(XZ_m,NZ_m\subseteq Z_{m+1}\) from grade eight.
Their old scalar commutators vanish on the five copies
after subtracting the true seventh-printed part, so lie
in \(BP_3\subset Z_9\). The seventh correction remainder
is already a true size-nine residual modulo \(BP_3\)
from applying the matrix to \(c^7\); there is no new
sixth print. Thus these transfers use true rooted
inputs, not an arbitrary moment frame. By transposition
and the \(Z_8\) rank bound,
\(W_8=GP_3\). The next grades are \(W_9=GP_2\),
\(W_{10}=GP_1\), \(W_{11}=\mathbb RG\): clock pads give
the lower dimension bounds, and each equality stall
would require another independent clock pad at seven
distinct proper sites. Therefore the marker conditions
here follow from the actual principal grades. A fold
without the genuine local axis, or without its original
decoder and copy conditions, is outside this application.

## Exact replay

The coefficient-span checker is standalone and only uses
SymPy and python-flint modular linear algebra.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
