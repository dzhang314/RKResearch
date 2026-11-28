# Characteristic-17 top cuts and a paid 19-row lower control

This is a mathematically scoped obstruction for the four-literal-
trapezoid, three-copy, rank-four Jacobi continuation of the explicit
non-AP remainder
\[
 C=\{1/18,1/6,1/4,1/3,1/2,2/3,5/6\}
\]
over \(S=\mathbb Z[1/12!]\). The scalar moment quadrature is exact
through degree eleven. This does **not** exclude other heads, other
remainder chronologies, or unrestricted 19-stage DIRK12 tableaux.

## The whole-ideal test

Write \(x\) for the reverse clock and \(y=1-x\). Let \(\mathit K\)
be the actual causal reverse transpose, with terminal row first,
four proper trapezoids next at clocks \(H\), and then all seven
nontrap slots in \(C\). The first two nontrap slots \(g,k\) are
not merged. Assume there are three genuine old copies among the
remaining five and that the top tests use the actual rank-four
polynomial space \(f(0)=f(z)=0,\ f(u)=\eta(u)f(r)\), all of degree
at most six. Write
\(\mathbf W_j=\mathbf w\odot\mathbf y^j\) and
\(\boldsymbol\Delta=\mathbf G-\mathbf W_3/6\). The signed
\(\boldsymbol\Delta\) is zero at the terminal and the four
trap rows, as required by the literal low flags.

The lower actions in this chart are
\[
 K\mathbf W_0=\mathbf W_1,\quad K\mathbf W_1=\mathbf W_2/2,\quad
 K\mathbf W_2=\mathbf W_3/3+\mathbf G,\quad
 K\mathbf W_3=\mathbf W_4/4+(3/2)\mathbf y\odot\mathbf G,\quad
 K\boldsymbol\Delta=\mathbf y\odot\boldsymbol\Delta/4.
\]
The paid \(\mathbf G\) has zero moments against \(x^1,\ldots,x^8\).
The two top tests for an actual \(f\) require
\(\langle f,K\mathbf W_4\rangle=\langle f,\mathbf W_5/5\rangle\)
and \(\langle f,K(\mathbf x\odot\mathbf G)\rangle=0\).

Set \(f_*=X\prod_{c\in C\setminus\{g,k\}}(X-c)\). It is an
actual top test: it vanishes at each merge and has degree six.
Let \(Q(Y)\) be the monic polynomial vanishing at the terminal
reflected clock 0 and the three reflected trap clocks other than
a chosen \(h\in H\). Denote its degree-four coefficients by
\(q_0,\ldots,q_4\). Use \(\ell(X)=a+bX\), determined so the input
\[
 \mathbf L=\mathbf w\odot Q(\mathbf y)
             +\ell(\mathbf x)\odot\boldsymbol\Delta
\]
vanishes at both \(g,k\). This uses only the units
\(\Delta_g,\Delta_k,k-g\). Now \(\mathbf L\) is zero on the
first seven rows except possibly at the single head \(h\).
Literal chronology and the support of \(f_*\) give the exact
identity
\[
 \langle f_*,K\mathbf L\rangle
   = w_h Q(1-h)\sum_{i=0}^{6} f_*(x_i)K_{i,h}.
\]
There is no later-row contribution hidden in this read.

Let \(I_j=\int_0^1 f_*(X)(1-X)^j\,dX\).
From the paid flags and scalar exactness, the left-hand side equals
\[
 L_h=\sum_{j=0}^4 q_j I_{j+1}/(j+1)
        - a I_4/24-b(I_4/24-I_5/30).
\]
For example \(K\boldsymbol\Delta\) reads as \(-I_4/24\).
Also \(\mathbf x\odot\boldsymbol\Delta=
\mathbf x\odot\mathbf G-(\mathbf W_3-\mathbf W_4)/6\);
the top annihilation and the lower \(\mathbf W_3\) read give the
last term. The \(\mathbf G\) terms disappear because
\(f_*(0)=0\) and even \(f_*(X)(1-X)\) has degree at most seven.
The scalar integral ignores the unscored origin for the same reason.
It follows over \(S\) that \(w_h\mid L_h\), even with signed
weights, not merely that one residue condition holds. On any
paid affine family \(w_h=a_h+b_h s,\ L_h=c_h+d_h s\), its unpaid
weight numerator must divide the unpaid part of the constant
\(b_h c_h-a_h d_h\), unless that constant is zero. This is a
useful parameter screen before any numerical coefficient fitting.

## The fixed-geometry residue obstruction

The terminal clock 1 and the actual first remainder clock \(1/18\)
coincide modulo 17. For the seven literal head sets in the replay
these are the only colliding scalar sites. The resulting 12-label
degree-eleven quadrature is uniquely determined by its Vandermonde.
Therefore its four head weights are fixed modulo 17, for **every**
paid terminal score. For each set one specified head weight is zero.
In the cut calculation the individual score split at 1 is irrelevant:
if \(1/18\) is \(g\) or \(k\), its mask \(Q(1-x)\) vanishes modulo 17.
The calculation uses no division by a zero weight.

The six slot pairs are drawn from the four unit-offset sites
\(1/18,1/6,1/4,5/6\). The exact 7-by-6 table has 39 nonzero
entries, ruling out their continuations for all paid terminal
scores. Four of the displayed head sets are excluded at every
eligible pair. The three zero entries are **not** existence claims.
The standalone finite-field replay constructs the aggregate
quadrature and tests all 42 cuts. The core Lean receipt computes
the actual zero scores and all table entries using kernel reduction
on all four listed releases; the general paid chronology argument
above is separate.

## A literal lower positive control in an excluded chart

At \(H=(-1/2,-1/6,7/18,7/6)\), \(\theta=1/12\), \(g=1/18,k=1/6\),
the lower rules and all three whole copies really can be paid.
The four trap weight numerators have pairwise coprime unpaid parts;
the terminal score is a unit. Therefore the four ordinary reverse
moments on the first five donors have a paid Bézout split. Pick the
literal later diagonal \(y_i/4\), use this split for the other four
moments, and obtain all the displayed low rules as well as
\(K\mathbf G=\mathbf y\odot\mathbf G/2\). The construction script
turns this raw transpose into the actual 22-row splice, verifies
the three literal whole-row differences, and redirects them onto
the previous ten-row old bank. The folded 19-row rational matrix
has ordinary unequal diagonals and all coefficients in \(S\).

An independent scaled-integer rooted replay checks all 3,047
conditions through order eleven and exhibits nonzero order-twelve
defects. This is a positive control for the paid lower portion
only. The order-twelve top obstruction for this head is already the
nonzero residue \(2\) in the table, regardless of attempts to improve
this particular lower fit.

The same independent replay takes the integer gcd of all scaled
order-twelve defects. It has no unpaid prime factor. Thus the lower
control is actually of exact order eleven over every nonzero
commutative ring with \(12!\) invertible: a Bézout combination of
the next defects is a unit. This does not improve any order-twelve
bound.

Replay with Python 3 from this directory: `python3 replay.py`,
`python3 construct-lower.py /tmp/dirk12-lower-control.json`, and
`python3 verify-lower.py /tmp/dirk12-lower-control.json`.
The generated JSON should match the checked-in literal byte for byte.
