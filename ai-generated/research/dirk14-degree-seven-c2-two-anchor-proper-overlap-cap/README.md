# One proper overlap forces the non-tilted old sixth correction

This is a scoped exclusion for the real degree-seven 12+8
fold with the certified old
[$X\rho_6$ Jacobi contact](../dirk14-degree-seven-c2-two-anchor-shared-endpoint-old/README.md),
including any moved old fixture preserving that contact.
The eight new numerical clocks are distinct and individually
live; exactly one overlaps the five literal old pure copy
clocks, at $X=s\ne0$. The old pure copies include both
endpoints and contain all old output weight. This does not
exclude multiple overlaps, repeated or zero-weight new
sites, or a different old correction shape or fold.

The proof also gives a necessary condition for any old
bank with the same clock-padded ranks and actual zero
sixth correction at both endpoints: its actual sixth
correction at the five pure rows must be the values of a
single **non-tilted** degree-eight Jacobi polynomial, not
those values divided by $X$.

## The genuine first-head column

Use the exact clock/unary transfer of the
[single-endpoint theorem](../dirk14-degree-seven-c2-two-anchor-single-overlap-cap/README.md),
through the original moment conclusions, but do not use
its prescribed endpoint overlap. Write $B$ for the monic
five-copy old hull in $X=1-c$, $Z_m$ for the actual
rooted residual span through size $m$, and
$W_m=Z_m^\perp$ in the eight physical new coordinates.
The transfer through $Z_9$ and its clock and unary pads
uses only the old clock-padded ranks and seven distinct
new sites off $B$. Thus it gives

$$
BP_3\subset Z_9,\quad BP_4\subset Z_{10},\quad
BP_5\subset Z_{11},\quad BP_6\subset Z_{12},\quad
BP_7\subset Z_{13},\qquad
X Z_m,N Z_m\subset Z_{m+1}\ (m\ge8).
$$

The true corrections $\gamma_i=k_i-K_i$ have
$\gamma_6\in Z_8$ and $\gamma_7\in Z_9$,
independently of the new placement. The true $D_0,D_1$
belong to $W_{13},W_{12}$, respectively. Hence they
vanish away from the one overlap since $B\ne0$ off
it and $P_6$ evaluates onto seven distinct sites.

Reverse physical new chronology and conjugate $N^\top$
by its individually live weights to obtain the actual
lower triangular reverse operator $\widehat A$.
The first reverse row cannot be an off-overlap row:
its clock would be nonzero (the old endpoint $0$
is disjoint from all new clocks in this chart),
and its only self tap could not give both true C(2)
scalar equations. Thus its actual first row is the
overlap $s$. With its self tap $a$,

$$
D_1(s)-sD_0(s)=w_s s^2/2\ne0.
$$

It follows that the actual coordinate unit $e_s$
belongs to $W_{12}$. By unary closure,
$N^\top e_s\in W_{11}$. Crucially the latter has a
**nonzero** off-overlap restriction: at the first
actual off row, with clock $u$, the donors are just
$s,u$. The true two primitive equations there fix
its tap to the first head to $u^2/(2(u-s))\ne0$.
All of $u,s,u-s$ are live by the off-overlap
hypotheses. Undoing the nonzero-weight conjugation
does not kill this tap.

Subtract a multiple of $e_s$ from $N^\top e_s$ to
remove its local component and call the resulting
vector $H\in W_{11}$. On the seven off sites $H$
is the full-support cofactor of $BP_5$: the
degree-five Vandermonde has a one-dimensional kernel,
whose seven cofactor values are all nonzero.
Thus $H,XH,X^2H$ are independent **off** the overlap
and lie in $W_9$ by genuine clock pads. Together
with $e_s$ they give $\dim W_9\ge4$. The four
independent directions $BP_3\subset Z_9$ give
the reverse bound, so

$$
                             Z_9=BP_3 .
$$

In particular both actual correction residuals
are polynomial evaluations in this space.
This argument does not assume that $D_2$ is
diffuse, local or zero, and does not classify
any potential pole or extended head behavior.

## The original old sixth correction mismatch

Since $\gamma_6\in BP_3$, the polynomial
$S=K_6+\gamma_6$ has degree at most eight and
equals the true printed sixth correction on
**all** weighted physical sites, including both
copies of the overlap. Its endpoint values vanish
by the actual old endpoint conditions. The true
order-fourteen unary tests give sixth correction
moments through degree six; through degree five,
the signed scalar rule has enough degree to
turn them into $\int_0^1 X^jS(X)\,dX=0$.
Factoring the endpoints, positive definiteness
for $X(1-X)$ against $P_5$ makes this polynomial
space one-dimensional. Thus

$$
S=\lambda\Lambda,\qquad
\Lambda=X(X-1)P_6^{(1,1)}(2X-1) .
$$

At the actual old pure copies, $S$ equals the old
printed $\rho_6$. But the certified old contact is
$X_i\rho_{6,i}=\lambda_0\Lambda(X_i)$ with
$\lambda_0\ne0$ and at least two distinct nonzero
interior $X_i$ where $\Lambda$ is nonzero. The
first post-ninth pure copy and the last pure copy
are such sites (both certified variants have live
divisions there). No constant $\lambda$ can give
both ratios $\lambda_0/X_i$. This excludes the
single proper overlap for these actual old banks.

For a different old bank satisfying the non-tilted
condition with $\lambda\ne0$, the true sixth
correction moment with six reflected pads is also
paid. Let $\tau=\sum b_i X_i^{14}-1/15$ be the
actual degree-fourteen scalar excess. Since the
scalar rule pays every lower degree, this last
moment forces

$$
\tau=-\frac{\int_0^1 X^6\Lambda(X)\,dX}{[X^8]\Lambda}
      =\frac1{154594440}.
$$

This is another necessary condition for a changed
non-tilted old bank, not a certificate of it or of
any resulting method.

## Replay

Independent exact Python/SymPy checks the two original
first-off tap identities and the Jacobi moments. The
causal transfer is from `167e037e` and the old
Jacobi contact appears at `da24a0b3`.

```sh
sha256sum -c SHA256SUMS
python3 -B replay.py | diff -u expected.txt -
```
