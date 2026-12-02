# A second exact fifth-delayed DIRK14 scalar/eighth sheet

This is a partial real 8+12 fold, not an order-14 tableau or
a new upper bound. It pays all scalar moments through degree
13, the nine weighted-height moments, the original 72 reads
on eight physical reverse rows, and two genuine forward
restores with either actual old embedding. No ninth or
remaining weighted order condition is inferred.

## Actual old and late inputs

Use the exact opposite double-null old bank at
$r_{\rm old}=249/1000$ from the
[six-positive-scales proof](../dirk14-eight-old-quartic-opposite-a/README.md).
Its endpoint parameter is
$a=\tfrac12+\sqrt{\tfrac18-\tfrac32(\tfrac12-r_{\rm old})^2}$.
Take the largest of the six distinct positive real roots of
the original old Jacobi equation, $s\in(.9392,.9395)$, on the
already isolated branch; keep $X_b=1-s$ and $X_*=1-as$.
In particular $0<X_b<X_*<1$ and both Jacobi feet are live.
Fix the independent late scale $\eta=34/25$.

Unlike the [earlier scalar root](../dirk14-null-restore-fifth-delay-moving-scalar/README.md),
all three late proper clocks $r,u,v$ move. Set $u=r\kappa$;
the first five actual rows use the verified exact
[$\mathbb Q(r,u)$ identities](../dirk14-null-restore-fifth-delay-ru-ingress/README.md).
The fourth height quadratic uses the negative radical,
and the true returning repeat at the physical eighth row
uses the positive radical. The unsquared fifth-proper
contact supplies physical row seven, with exact zero self
by the original primitive differences. The eight rows
are literal lower-triangular rows in the reverse
coordinates. The repeat has two different original heights
and opposite $g$ entries, not one pooled row, and its
eighth self is strictly nonzero. The regularity checks in
the executable include all feature inverses, radicals,
nonzero proper heights, exact polynomial divisions with
their prior identity proofs, and the leading pooled-height
interpolation coefficient. All 72 original comparisons
are also enclosed after reconstructing the new rows.

## Simultaneous real scalar root and physical checks

Let $Y_i,h_i$ be the six distinct proper numerical labels
and their true heights, with half the second height for
the two equally weighted copies of $Y=1$. Keep the signed
formulation of the preceding scalar proof:
\[
 E_6(X)=\prod_i(X-\eta Y_i),\qquad
 W(X)=X(X-1)(X-X_b)(X-X_*),\qquad
 \Omega=W E_6 L_3 .
\]
Here $L_3$ is monic cubic. The cardinal height and hull
relations are the seven identities
\[
 \int_0^1 W L_3 X^j
 =\beta\eta^j\sum_i\frac{Y_i^{j+1}}{h_i E_Y'(Y_i)}
 \quad(0\le j\le6),\qquad
 E_Y(Y)=\prod_i(Y-Y_i),\quad U=\eta^4\beta .
\]
The tests in degrees zero through five give the cardinal
basis on the six actual labels: insertion of the
$E_6$ test gives precisely $\int_0^1\Omega=0$ as the
seventh identity. Use the nonzero product of the six
individual $h_i$ to clear each marked sum without division
by a height in its numerator. Solve the first three
equations with the live cubic Hankel system, and use the
fourth amplitude pivot to determine $U$. The final three
residuals are solved **simultaneously** in $(r,\kappa,v)$.
The old equality is separate, exact already by its
simple-root selection and not an extra fitting equation.

The executable verifies the three-variable outward
contraction on a radius-$10^{-60}$ box, whose explicitly
stored decimal center is rounded to exact dyadics; the
preconditioner defect has max row sum less than $10^{-4}$
and the center error less than one third radius.
It follows that there is a common real point near
\[
 (r,\kappa,v)=(.4794746768,\ .3900939055,\ .6661103477).
\]
The three real simple cubic roots are isolated in
$(.195,.196),(.588,.589),(.943,.945)$.
This gives 13 numerical sites with all gaps greater than
$.012$. The new weights are the exact cardinal integrals
at those sites, splitting the one repeat into equal
physical shares. Each of the 14 physical weights has
absolute value greater than $2\cdot10^{-8}$ and the
constant cofactor satisfies
$9.2\cdot10^{-10}<U<9.3\cdot10^{-10}$.
The degree-12 cardinal rule extends through degree 13
by the hull equality. The nine weighted-height moments
for $B_2 P_8$, $B_2=(X-1)(X-X_b)$, follow by the same
barycentric degree argument, and are independently
enclosed in the actual weights. The order-15 pure scalar
difference $-15\int_0^1 X\Omega$ is strictly positive.

Finally, rebuild each old embedding at its respective
eighth clock in $(.895,.897)$ or $(.827,.829)$. The
eight old rows, exact quartic decoder, original rank
checks, and its evaluation/integration copies are from
the old-bank proofs. The first forward restore takes
the original double null at $X_*$; the second uses the
largest unused cubic filler. In old units the latter
clock is $(1-X_{\rm filler})/s$. The weighted scale and
primitive pivot are strict, and the two forward rows
remain chronological with their original literal row
sums and $N\sigma=F$ checks. For each old embedding all
200 original profiles through stage size eight (on the old
bank and both physical forward rows) are replayed again
at this scalar root; exact rank-upper arguments are
inherited from the earlier old proofs. Neither forward
restore touches the first eight paid reverse rows.

## Replay

SymPy and python-flint. All three direct predecessor
manifests and the prior common arithmetic are checked.
The sources are immutable and replay does not use network.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 python3 -B replay.py | diff -u expected.txt -
