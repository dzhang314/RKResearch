# Zero origin mass and one proper repeat in the three-copy rank gate

These are two extensions of the
[three-copy pre-anchor rank theorem](../dirk14-three-copy-distinct-pre-anchor-rank/README.md).
They retain its actual old copies and full \(U=BP_3\), the literal
restore, the twelve physical new rows, and the degree-thirteen
ordinary scalar rule. The formula uses a signed **pooled** cardinal
base when a proper pair repeats. It does not replace actual
elementary vectors by pooled vectors.

## The reverse-zero output weight may vanish

In the distinct theorem the pre-anchor relation is on twelve
parameters \((p,f)\in P_6\times T\), \(\dim T=5\). The equation
\(w(0)p(0)=\mathsf H(0)f(0)\) either forces \(p(0)=0\) for a live
origin weight, or is the zero equation. In the latter case replace
it with the explicit scalar equation \(p(0)=0\). In both cases
there are at most eleven equations. A nonzero solution has
\(p\ne0\) by the same proper-site interpolation argument. This
earns the only extra hypothesis for the positive integral proof,
without dividing by the origin weight. Nothing else in the rank
or original-tree conclusion changes.

## One true pair at a nonzero proper clock

Suppose the eleven new proper **physical** rows now have ten
distinct numerical labels and the only repeat is one proper pair.
Zero is still a unique new row with \(\mathsf H(0)=0\) and can have
any scalar weight. There is no overlap with an old copy. At each
proper numerical label \(x\), assume the true sum of the corresponding
marked components obeys
\[
   B(x)\sum_{i:X_i=x}\mathsf H_i=\frac{K}{L'(x)},\qquad K\ne0 ,
\]
where \(L\) is the ten-label monic proper hull. The individual
marked components at the repeated clock can differ, and its
individual scalar weights and scalar pool are unrestricted. In
particular \(\mathsf H\perp BP_8\) for all scalar tests on the
physical rows.

For \(T\subset P_4\) with \(\dim T=5\) the same pre-anchor
dimension argument, including the optional \(p(0)\) equation, gives
a true relation between \(wp\) and \(\mathsf H f\) on the first
eleven physical rows. With \(p=0\), \(f\) would vanish on at least
nine distinct proper labels: if the final row is a singleton the
other nine still have a live marked component because their pools
are live, and if it is a copy of the pair the nine singletons are
all present. Thus \(p\ne0\).

The two integral tests from the preceding theorem remain literal.
\(C=B(X)(X-z)\) vanishes on the actual final row and also on any
earlier copy of \(z\), without requiring the earlier physical
row to be zero or equal to the final row as an action. The marked
cardinal sum now uses degree at most \(4+1+3=8\). The second
test uses that \(M\) is causal on **physical** rows: the initial
relation need only fail at the one actual last coordinate, and
its transpose output is supported there. Thus both tests and the
strict positive square use the unchanged proof, including all
signed pooled and zero-origin cases. The conclusion is
\[
 D_j\perp U\ (0\le j\le6),\quad M(\mathsf H T)\perp U
          \quad\Longrightarrow\quad \dim T\le4
 \quad(T\subset P_4).
\]

## The literal quadratic branch is already vetoed by a bush

In this one-repeat chart consider the same actual laws
\(D_2=G=\lambda\mathsf H\) with \(\lambda\in P_2\) nonzero and
\(D_5=\mathsf H P,\ M(X^2G)=\mathsf H Q\) with \(P,Q\in P_4\).
The original size-eleven bush is \(c^{10}\) on every row by
consistency. Its residual after the actual degree-five decoder
is \(BR\), where \(R\) is monic of degree seven, since the old
copy evaluations are literal and the coefficient of \(X^{10}\)
in \((1-X)^{10}\) is \(1\). Its true \(D_2\) pairing is an
original order-fourteen requirement. On ten proper labels it equals
\[
       G\cdot Z(c^{10})=K[X^9](\lambda R)=K[X^2]\lambda .
\]
The first equality is the exact leading-cardinal identity in
degree nine, using the genuine marked pools. A genuine quadratic
\(\lambda\) is therefore impossible in this repeated chart.

For the remaining affine or constant \(\lambda\), the three
original-tree transfers of the distinct theorem still force
\(M(GP_3+\langle\mathsf H P,\mathsf H Q\rangle)\perp U\).
The first-extension polynomial budget is now \(1+4+k\le8\)
for \(k\le3\), and the double extension uses \(1+7=8\) and
\(4+4=8\). The new rank gate applies because
\(\lambda P_3+\langle P,Q\rangle\subset P_4\). It forces
\(P,Q\in\lambda P_3\) as before. The four-direction sufficient
graded reads also carry over with this same adjusted budget:
\(1+(11-n)+(n-4)=8\); every transport still follows from the
actual lower triangular matrix, not from compression.

This does not address a repeat at the origin, distinct pooled
marks not satisfying the stated cardinal law, more repeats, old
overlap, a different old rank, or the unrestricted width-twenty
problem. In neither topology is a tableau with the rank-four
laws asserted.

## Replay

The rational replay pins the preceding theorem and checks the
pooled cardinal, origin replacement, and revised grade budgets.
The analytic proof uses no sampled signs or intervals.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 python -B replay.py | diff -u expected.txt -
