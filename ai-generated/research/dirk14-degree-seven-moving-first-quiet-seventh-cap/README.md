# No seventh in the moving rank-four first-quiet two-parameter family

Keep the literal
[two-parameter six-row old bank](../dirk14-degree-seven-moving-first-quiet/README.md),
with chronological clocks $(0,1,r,z,w,w)$, first proper heights
nonzero, and the last copy having height zero.
This result excludes a seventh chronological old row **in this
family** under the same required full degree-seven decoder
feature matrix $P_7+hP_2$ and true $F_6=hP_2$, $\dim F_7=4$.
It does not assert that all other first-quiet components or DIRK14
widths fail. The first-six bank itself remains valid.

The four inherited live distinct dirty clocks force $F_7=hP_3$:
pad the actual $h=Ac^2-c^3/3$ with leaves. The original tree with
two size-three star children puts $h^2$ in $F_7$, forcing every
live height at clock $x$ to equal the specific inheritance cubic
$M(x)$. A live row at an earlier dirty label would therefore
duplicate its entire $(c,h)$ feature row and is impossible in the
proposed full decoder. The origin is **not** one of these four
labels; a live origin return is included in the following algebra.

## Two true seventh outputs, with no numerical fit

Use the preceding letter $\Pi$ for the four-dirty hull,
$C_5=t\Pi$, and the true earlier scalar/mark output polynomials
$T_j,R_j$ (calibrated from the actual four live rows).
For $p\in P_m$ write $K_m(p)=\sum_{j=2}^m [t^j]p\,T_j$.
The claimed extension would have to obey these same output
polynomials: by the original grade and clock pads, $F_5=hP_1$
and $F_6=hP_2$, and the two additional size-seven reads have
their deviations in $F_7=hP_3$. Evaluation at the four earlier
distinct live dirty clocks determines each of these polynomials.

The actual input $h(t-w)$ agrees with
$p=(t-w)M-w\theta\Pi$ on all six earlier rows.
At the new physical row its difference from $p$ is
$w\theta\Pi(x)$ if $h_x=M(x)$. Thus the diagonal is forced to be
\[
 \omega(x)=
 \frac{M(x)(R_1(x)-wR_0(x)-K_4(p)(x))-Jp(x)}
      {w\theta\Pi(x)} .
\]
The numerator vanishes at each earlier dirty clock by original
causality; its quotient by the hull is affine. Here $w$, $\theta$,
and $\Pi(x)$ are nonzero on this branch, with no division by $x$.

The remaining truthful scalar degree-five read implies
\[
 Q(x)=\frac{JC_5(x)+M(x)K_5(C_5)(x)-\omega(x)C_5(x)}{\Pi(x)}=0 ,
\]
since $C_5$ vanishes at all six earlier donor coordinates.
Independently the actual marked difference
$A(c^2h)-wA(ch)$ has input $t(t-w)h$, which agrees with
$m_p=t(t-w)M$ on every donor including the new dirty self.
The earlier origin and the quiet repeat are killed by the two
scalar factors respectively. Therefore
\[
 U(x)=\frac{J m_p(x)+M(x)(K_5(m_p)(x)-R_2(x)+wR_1(x))}{\Pi(x)}=0.
\]
Both numerators have degree at most six and all four earlier
dirty factors. These are the two actual outputs from the original
rooted shapes, not extra fitted axes.

The exact replay uses the complete physical earlier-five
data and computes the undivided quadratic resultant
\[
 \operatorname{res}(Q,U)=
 \frac{25r^2w^8 N^2 D^2}{5184 B^2 E^4},
 \qquad
 N=3rw-5r-2w^2+3w,\quad D=5rw-10r-3w^2+5w.
\]
Here $B=w^2-5w+5$, and
\[
 E=15r^2w^2-60r^2w+50r^2-20rw^3+75rw^2-60rw
        +6w^4-20w^3+15w^2 .
\]
For transparency, the exact guarded identities, with
$G=5r^2-5rw+w^2$, are
\[
 6B h_r=rG,\qquad 72 GB^2 k=5w^2 D,\qquad
 Dz=wN,\qquad 6E h_w=w^3G .
\]
The original distinctness and chart guards give $r,w,z,B,k,h_r,h_w$
nonzero, hence $G,D,N,E$ are all nonzero. Resultant nonvanishing
does not assume either leading quadratic coefficient is live.
A common actual finite root implies the displayed resultant
is zero directly in the two coefficients' equations, even
in a degree-loss specialization. Thus no dirty row extends.

## No quiet seventh either

At a quiet row all original deviations through seven vanish.
Use the three actual zero-input expressions on the earlier six
rows, whose scalar parts up to signs are $C_5,p,m_p$ as above
and whose other parts lie in $hP_2$. Each scalar primitive
has the factor $t^2(t-w)^2$ by the paid sixth identities and the
zero input values at both clocks. Their three quotients have
degree at most two. They are independent: evaluating the scalar
inputs at any two of the distinct live clocks $1,r,z$ kills
$C_5$ and gives $p=(t-w)M$ and $m_p=tp$ with both $p$ values
live. The two associated coefficients must be zero, and then
the $C_5$ coefficient is zero. Integration preserves independence.
Thus the primitive quotients span $P_2$.

At any seventh quiet clock $x\notin\{0,w\}$, every one of these
polynomials $F=Jp_0$ must satisfy $F(x)=A_{77}F'(x)$: on the
six previous coordinates the marked input is literally zero,
and the new scalar input is $F'(x)$. Taking the quotient
polynomial $t-x$ and then the quotient constant $1$ gives
a contradiction. In particular a quiet copy at any of $1,r,z$
cannot bypass this test. The remaining clocks $0,w$ duplicate
an existing quiet feature row.

## Replay

Requires the exact predecessor from the opening link. With
Python and SymPy, from this directory:

    sha256sum -c SHA256SUMS
    python3 -B replay.py | diff -u expected.txt -
