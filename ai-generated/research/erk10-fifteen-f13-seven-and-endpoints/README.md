# Seven nonzero high labels over \(\mathbb F_{13}\)

The [pure five-opening order-ten decoder](../erk10-five-opening-nonsplit-kernel/README.md)
has no ten-high continuation over the prime field \(\mathbb F_{13}\)
with exactly seven distinct nonzero high clocks, all physical
high scores nonzero, and its unique endpoint first in reverse.
This includes **zero grouped mass** on a repeated clock.
It is not an unrestricted 15-stage bound; no 13-adic upper changes.
[TERMINAL.md](TERMINAL.md) handles larger label counts; [DOUBLE-SIX.md](DOUBLE-SIX.md)
handles exactly two endpoint copies on the six-label mesh.

## Nine scalar meshes and the true grade-four cofactor

Use reverse ordinates \(y=1-x\), \(Y=\operatorname{diag}(\mathbf{y})\),
and \(K=B^T\) in reverse coordinates. The high endpoint is
\(y=0\); the scored opening origin is \(y=1\).
For eight scalar sites, degree-nine quadrature is equivalent
to the two moments of the nodal hull vanishing, with masses
given by the cardinal integrals. All choices of the six
other residues yield nine meshes. Exactly three have no
zero grouped masses. Each of the others extends the
unique six-high-site rule by one zero grouped mass,
which must use at least two physical rows if scores are live.
Neither of those rows' weights is required to vanish.

The [paid plateau result](../erk10-five-opening-plateau-endpoint/README.md)
gives \(K\mathbf{w}=Y\mathbf{w}\), the rank cap
\(\dim D_4\le3\), and no invariant silent plateau.
The unique physical first endpoint has all positive word
defects zero. The six positive grade-three probes kill all
six ordinary nonendpoint aggregates, so \(D_3\) is pure.
The true grade-two vector
\(\mathbf{u}=K(Y\mathbf{w})-Y^2\mathbf{w}/2\)
is nonzero: otherwise \(K-Y/2\) on the strictly causal
ordinary block kills \(Y\mathbf{w}\), despite its
invertible diagonal and live ordinary weights.
The rank cap and no-silent-plateau argument give
\(D_2=\langle\mathbf{u}\rangle,\dim D_3=2,\dim D_4=3\).
The five grade-four probes allow precisely one aggregate line
on the **six** ordinary ordinates, with cofactor
\[
 \gamma_y=\frac{1}{(1-y)\prod_{z\ne y}(y-z)} .
\]
Thus for the new grade-four vector \(\mathbf{r}\),
\(\sum_{i:y_i=y} w_i r_i=\lambda\gamma_y\), where
\(r_i\) is score-divided. Such normalization uses the
live **physical** weights. A leaked singleton has
\(r_i=\lambda\gamma_y/W_y\), where \(W_y\) is necessarily
nonzero at a singleton. A zero mass at a repeated label
is never divided out. The reconstruction works with the true
strict operator \(L=\operatorname{diag}(\mathbf{w})^{-1}
K\operatorname{diag}(\mathbf{w})\).

## One, two or three supported grade-two labels

**One.** The [one-active contact proof](../erk10-fifteen-f13-clustered-one-active/README.md)
gives the true second grade-three basis vector \(\mathbf{v}=K\mathbf{u}\).
Let the first ordinary label be \(a\) and the first nonzero
\(\mathbf{v}\) ordinate \(b\), possibly \(b=a\).
Before that all ordinary rows use \(a\), with
\(q_a=-a^2/2\) and \(v=0\), where \(q=u/w\).
If every \(a\)-copy occurs before first \(b\ne a\), then
the \(a\)-pool must have zero mass and the line must be
pure; both conditions are tested without division.
The two anchor reads give
\[
\begin{aligned}
 \tilde{\mathbf{G}}&=(2a/3)\mathbf{u}+
                    (-2+4b/(3a))\mathbf{v},\\
 Y\mathbf{v}&=b\mathbf{v}+\epsilon\mathbf{r},\quad
 K\mathbf{v}=\delta\mathbf{r},\\
 \tilde{\mathbf{J}}&=(a^2/2)\mathbf{u}+
                  (b^2/a-2a)\mathbf{v}+\alpha\mathbf{r} ,
\end{aligned}
\]
where \(\tilde{\mathbf{G}}=KY^2\mathbf{w}-Y^3\mathbf{w}/3\)
and \(\tilde{\mathbf{J}}=KY^3\mathbf{w}-Y^4\mathbf{w}/4\).
If \(\mathbf{r}\) leaks, then \(\epsilon=0\), because
\(\mathbf{v},Y\mathbf{v}\) are both aggregate-exact;
thus \(v\) is supported at \(b\) in this branch.
The actual six predecessor columns are \(1,y,y^2,y^3,q,v\).
The first physically nonzero corrected row determines the
projective direction \((\epsilon,\delta,\alpha)\);
subsequent rows obey that actual direction.

**Two.** Now \(D_3=\langle\mathbf{u},Y\mathbf{u}\rangle\).
Before the first different active \(b\), all ordinary
coordinates are at \(a\) with their original \(q_a\):
\(K\mathbf{u}=H(Y)\mathbf{u}\) where \(H(a)=0\),
and a dormant different label would need a nonzero tap
onto its sole \(a\)-donor while that read kills the tap.
All nonzero first \(q_b\) are allowed, including repetitions
of \(a\) before \(b\) as above. The first \(a,b\) give the
two grade-three affine coefficients and the active modes
of \(\tilde{\mathbf{J}}\) and \(KY\mathbf{u}\).
Subtract those active modes so the two remaining grade-four
vectors are proportional to a line \(\mathbf{r}\)
zero at the first \(a,b\). Their projective direction is
set only on the first nonzero corrected row. The six
predecessor columns are \(1,y,y^2,y^3,q,yq\).
A pure active pair has \(r=0\) on both copies; a leaking
active pair and either triple allow the extra unknown
in the actual row solve.

**Three.** All three repetition slots then make three
active pairs; \(D_4\) is pure with basis
\(\mathbf{u},Y\mathbf{u},Y^2\mathbf{u}\).
The first three distinct ordinary labels must be the
three active \(a,b,c\), by the
[true early-shape calculation](../erk10-fifteen-f13-clustered-six-high/README.md).
An earlier repeat of \(a\) or \(b\) is forced to keep
its first ratio and is allowed if its mass is zero.
All such physical positions and affine row freedoms
are retained. At \(c\) its paid \(y,y^2,q\) reads
determine the admissible ratio and the two early taps;
the \(y^3,yq\) reads interpolate the two quadratic
multipliers at \(c\).

## Exact replay

For each new physical row, solve the actual predecessor
matrix including its ratio variables; project the entire
affine solution space. At every completed pool intersect
the possible common \(\lambda\) values over all live score
splits. This only drops conditions at still-open pools.
All five scans over the nine meshes fail before row seven.
The one-/two-active leaking and two-active pure scans
fail already before row six. No terminal or forward
cubic gate is needed for the exclusion. The constructive
terminal solver would pay the true grade-five and forward
cubic conditions before independently replaying the 1,205
rooted conditions, but no candidate reached it.

    python3 -B scalar.py
    python3 -B one_active.py 1
    python3 -B one_active.py 0
    python3 -B two_active.py 1
    python3 -B two_active.py 0
    python3 -B three_active.py
    sha256sum -c sources.sha256

The scalar support and masses are kernel checked in all four
Lean target versions. This does not make the entire mathematical
grade/chronology proof a native HasOrder theorem.
