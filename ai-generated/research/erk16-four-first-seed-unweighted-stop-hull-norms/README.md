# Three all-paid unweighted two-stop and full-hull scalar contradictions

Let \(K\) be a field with \(16!\ne0\). Let \(Q\ne0\) be a
polynomial of degree at most four, and let \(v,r\) be distinct
nonzero elements of \(K\). Assume the five stopped equations
\[
 \int_0^v Y^j Q(Y)\,dY=0\quad(j=0,1,2),\qquad
 \int_0^r Y^j(Y-v)Q(Y)\,dY=0\quad(j=0,1).
\]
Suppose \(Z\) is monic of degree \(N\) with both \(v,r\)
as roots and the full unweighted global moments are
\[
                    \int_0^1 Y^j Q(Y)Z(Y)\,dY=0
                              \quad(0\le j\le 11-N).
\]
Then the following three hull alternatives are impossible:

1. \(N=5\) and \(v,r,1\) are all distinct roots of \(Z\).
2. \(N=6\) and \(v,r,1\) are all distinct roots of \(Z\).
3. \(N=5\) with no additional root required.

The first alternative is a specialization of the third;
the separate degree-18 certificate is included as a smaller
check. This is a scalar statement. It does not assume or
claim that any of these stops or full global moments are
free on an actual tableau.

## 1. Exact reduction to the quadratic parameter ring

Set \(x=r/v\), so \(x\ne0,1\).
The [normalized unweighted stop calculation](../erk16-width25-eighth-nine-four-first-seed-sites-blind-four-ordered/README.md#2-the-positive-quadratic-after-exact-normalization)
uses coefficients and divisions paid in every characteristic.
Its two basis polynomials on the normalized coordinate \(T=Y/v\)
are the shifted \(L_3(T),L_4(T)\). The determinant of the
two stopped reads at \(x\) is
\[
               x^4(x-1)^6(10x^2-15x+6)/9.
\]
Regardless of ordering, it follows that
\(10x^2-15x+6=0\). In the first second-stop matrix row, after
canceling \(x(x-1)^2\) and reducing by this quadratic, the
two coefficients are
\[
                        (15x-14)/10,\qquad -(5x+6)/20.
\]
The first is nonzero: \(x=14/15\) evaluates the quadratic
to \(32/45\), a paid unit. Therefore the actual nonzero
\(Q(Y)\) is proportional to
\[
             Q_v(Y)=(5x+6)v L_3^v(Y)+(30x-28)L_4^v(Y),
                         \quad L_i^v(Y)=v^i L_i(Y/v).
\]
In particular this step retains degree four because \(30x-28\)
is nonzero. The variable \(v\) has not been assumed integral,
and no root beyond the actual \(v,r\) has been introduced.

Use the rational quadratic field
\(\mathbf Q[x]/(x^2-\frac32x+\frac35)\).
For the first two alternatives set \(Z_*(Y)=(Y-1)(Y-v)(Y-vx)\);
for the third use \(Z_*(Y)=(Y-v)(Y-vx)\).
The designated roots are distinct in the corresponding
hypotheses, so \(Z=Z_* S\) for a genuine nonzero monic \(S\)
of degree \(N-\deg Z_*\). The global moments say a coefficient
vector of \(S\) is a nonzero kernel vector of the Hankel matrix
\[
                M_{j,k}(v)=\int_0^1
                  Y^{j+k}Q_v(Y)Z_*(Y)\,dY.
\]
Rows are \(0\le j\le 11-N\); columns are
\(0\le k\le N-\deg Z_*\). The highest formal primitive
denominator is sixteen. All matrix entries therefore lie in
\[
       \mathbf Z[1/16!][x]/(x^2-\tfrac32 x+\tfrac35)[v].
\]
In particular no change of basis depending on the specialized
rank is used.

## 2. Fixed Sylvester resultants and norms that exclude every paid field

In the three alternatives, the replay constructs matrices of
shapes \(7\times3,\ 6\times4,\ 7\times4\). A maximal row minor
from the first consecutive rows is compared with maximal
minors on the following zero-based row sets:

| Case | Reference | Other row sets |
|---|---|---|
| \(N=5\), root one | \(012\) | \(013,014,015,016,023\) |
| \(N=6\), root one | \(0123\) | \(0124,0125,0134\) |
| \(N=5\), no additional root | \(0123\) | \(0124,0125,0126,0134\) |

The actual polynomial degrees of all used minors in the
three rows are respectively \(18,24,24\). Take the fixed
Sylvester resultant in \(v\) for each reference/other pair.
The exact rational calculation reduces its two coordinates
in the quadratic algebra and verifies that their denominators
have only paid primes. These denominators are also forced
by the universal Sylvester determinant expression in the
displayed ring. The degree numbers here are the nominal
degrees of the two polynomial inputs, not of their resultant.

For a resultant element \(A+B x\) take its norm
\[
                      A^2+\tfrac32 AB+\tfrac35 B^2 .
\]
All listed norms are nonzero, with paid-only denominators.
For each of the three cases, strip all \(16!\)-prime factors
from the integer numerators. The gcd of the remaining exact
integers is **one**. The replay checks the stripped sizes
and the gcds using rational quadratic polynomial remainders.
As an independent check on the resultant calculation, it also
matches every resultant to the direct nominal-size Sylvester
determinant at both roots of the quadratic modulo 107 and
at both roots modulo 109. This modular check is not used
to infer any failure or nonfailure over another field.

At a putative solution in any paid field, sending the
quadratic generator to its actual \(x\) is a ring map from
the localization above. Every maximum minor vanishes at
the common finite value \(v\) because the actual vector of
\(S\) is in the kernel. A finite common root makes each
nominal Sylvester determinant singular, even if the leading
coefficients drop: the evaluation vector is nonzero and
kills each shifted polynomial row. Thus each resultant
element maps to zero. Multiplying by its conjugate shows
that its rational norm also maps to zero. The verified gcd
of the stripped numerators is one, so the norms cannot all
map to zero when \(16!\) is a unit. This rules out every
paid field including arbitrary extension fields; it is not
a claim based on prime-field trials or specialization of
a chosen leading pivot.

Run python3 -B replay.py. The replay uses only the Python
standard library. The exact expected terminal output is
adjacent.
