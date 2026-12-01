# No proper virtual pure label through an invariant old discrepancy space

This concerns a **literal real lower triangular** stage block $A$,
with $c=A\mathbf{1}$. No scalar order, sign, normality, or monotonicity
assumption is imposed. For a subspace $F$ of physical stage vectors,
assume
\[
 c F\subseteq F,\qquad AF\subseteq F,\qquad
 Ac-c^2/2\in F,\qquad Ac^2-c^3/3\in F,
\]
where clock multiplication and powers are componentwise. Then no
nonzero numerical clock label $u$ has a nonzero-sum linear combination
of its coordinate evaluation rows annihilating $F$. The coefficients
of such a proposed combination could have **arbitrary signs**; we do
not require them to be method output weights or quadrature masses.

This also rules out such an annihilator on **any chronological prefix**,
for the restriction of $F$ to the prefix. In particular no literal
proper stage can have all vectors in $F$ vanish there.

## Causality and numerical pooling

If such a combination exists, take the *earliest* chronological
prefix admitting one at any nonzero label. Let $\alpha$ be the
combination supported on the chosen label $u$ within the prefix,
normalized by its nonzero sum so that $\sum_i\alpha_i=1$.
The last row in the prefix must occur in its support, otherwise
the same contradiction could be attempted at an earlier prefix.
Thus the physical last clock in the prefix is $u$.

The chronological donor vector $\beta=A^\top\alpha$ is supported
on that same prefix, by lower triangularity. It annihilates $F$
since $\alpha$ does and $AF\subseteq F$. For each distinct
numerical label $v$ of the full block, multiplication by the
polynomial clock projector
\[
 \pi_v(t)=\prod_{w\ne v}(t-w)/(v-w)
\]
preserves $F$, by $cF\subseteq F$. Hence each numerical pool of
$\beta$ annihilates $F$ separately: test $\beta$ on $\pi_v(c)f$.
For any $v\notin\{0,u\}$, the pool is already supported on the
strictly earlier prefix. Its sum must therefore be zero by
minimality. This deduction concerns pooled **sums**, not individual
signed taps, and does not drop any actual earlier physical copies.

The actual scalar primitive identities modulo $F$ give
$\beta^\top p(c)=\int_0^u p(t)\,dt$ for every $p\in P_2$:
the constant term uses $A\mathbf1=c$, and the other two
identities are the premises. But for $p=t(t-u)$, all possibly
live numerical pools evaluate to zero. Its oriented primitive
is $-u^3/6\ne0$ for either sign of $u$. This is a contradiction.

Equivalently, $F$ contains the indicator of every nonzero
numerical label. Indeed, if the all-ones vector on one label
were outside the restriction of $F$ to that label, a finite
dimensional separating linear functional would give exactly
the forbidden normalized annihilator. Once an all-ones
restriction is obtained, apply the clock projector to extend
it by zero at other labels. This stronger statement does not
assume that the origin is a physical stage.

## Actual rooted grade consequence

For the genuine original stage profiles
$v_\tau=\prod_i(A v_{\tau_i})$, with $v_\bullet=\mathbf 1$,
write
\[
 e_\tau=v_\tau-\frac{|\tau|}{\gamma(\tau)}c^{|\tau|-1},
 \qquad F_n=\operatorname{span}\{e_\tau:|\tau|\le n\}.
\]
Here $\gamma(\tau)=|\tau|\prod_i\gamma(\tau_i)$. Adding a leaf
child at the root gives $cF_n\subseteq F_{n+1}$. Adding a unary
root to $\tau$ and subtracting the corresponding scalar-star
input gives $A F_n\subseteq F_{n+1}$. Explicitly, if $|\tau|=m$,
the two true unary-root profiles are $A v_\tau$ and $A c^{m-1}$;
the coefficient of the second is $m/\gamma(\tau)$, so their
pure scalar output corrections $c^m/\gamma(\tau)$ cancel.

Thus **if $F_n=F_{n+1}$ for $n\ge3$**, the hypotheses above apply
to this common space. The two scalar errors are actual size
three and four discrepancies, and hence belong to $F_{n+1}$.
No claim is made for a plateau below this grade.
Any existence of a proper stage pure through size seven therefore
forces
\[
                     F_3\subsetneq F_4\subsetneq F_5
                       \subsetneq F_6\subsetneq F_7 .
\]
For the degree-seven old decoder with nuisance rank
$\dim F_6=3$, this **forces** true $C(2)$, namely $Ac=c^2/2$,
and $\dim F_3,F_4,F_5,F_6=0,1,2,3$, independently of the
chosen nuisance coordinate basis. In particular one cannot
free an early quadratic-defect axis at those same ranks.
The lemma alone does not exclude all nonmonogenic
one-label or high-axis architectures.

## Replay

    sha256sum -c SHA256SUMS
    python3 -B replay.py | diff -u expected.txt -

The exact arithmetic replay is standalone (Python and SymPy).
The arbitrary-size causal and finite-dimensional argument is
the proof above, not a finite numerical search.
