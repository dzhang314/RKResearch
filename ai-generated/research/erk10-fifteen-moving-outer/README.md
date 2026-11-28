# A three-parameter moving split-q chart and an anchored-unit obstruction

This applies to the ordinary-single-pair width-eleven raw chart
with reverse chronology
\((0,a,b,c,c,d,e,f,g,h,R)\), external origin \(y=1\), and
**the origin-root branch** \(A_0(1)=0\) of the affine cofactor.
No fixed \(g,R,d\) or decic is used. This is not a rational
15-stage nonexistence theorem for general ERK, or even for the
separate \(A_0(1)\ne0\) chart.

## Three exact outer moments and a unique cubic line

Write \(I(P)=\int_0^1 P(y)\,dy\) and \(J(P)=\int_0^y P(z)\,dz\)
as rational polynomial moment operators, and set
\[
\begin{gathered}
  M(y)=y^2(y-c)^2,\qquad \omega=210c^3-336c^2+168c-28,\\
  U(y)=(y-g)(y-h)(y-R),\qquad S(y)=(1-y)U(y),\\
  H(y)=y(y-c)\big[c(c-1)+(c(\omega-1)+2)y\big].
\end{gathered}
\]
The regular late geometry gives \(I(S\,J(M))=I(S(y-f)M)=0\).
The affine-cofactor origin value, after discarding only its
nonzero common scale and \(\tau=de\), is
\[
 I\big(S(y-f)y(y-c)(1+\omega y)\big)
 -(1-2/c)I\big(S(y-f)y(y-c)^2\big).
\]
Multiplying by nonzero \(c\) gives the exact third condition
\(I(S(y-f)H)=0\). This recovers all three outer equations, without
dividing by the \(h\) or \(f\) reconstruction denominators. Conversely,
when the original denominators are nonzero, the first two
equations recover the prescribed \(h,f\) ratios, and the third
recovers the origin value zero.

For fixed \(c,f\), these three linear forms on \(U\) give the
moment matrix \(L\):
\[
 L_{ij}=I\big((1-y)y^j V_i(y)\big),\qquad
 (V_0,V_1,V_2)=\big(J(M),(y-f)M,(y-f)H\big),\quad 0\le j\le3.
\]
Its signed minor vector \(\mathbf{m}\) has entries
\(m_j=(-1)^j\det L_{\widehat j}\). All four minors have
bidegree at most \((8,2)\) in \((c,f)\) and a joint clearing
denominator \(160030080000=2^{10}3^6 5^4 7^3\).
The replay computes them directly from the moment matrix.
With this clearing, the three resultants pairing \(m_0\)
with each other minor in the variable \(f\) have monic gcd
\[
 \operatorname{monic}\!\big(c^6 D(c)^2 Q_5(c)\big),
\]
where
\[
 \begin{aligned}
 D(c)&=210c^4-336c^3+168c^2-28c+1,\\
 Q_5(c)&=420c^5-1050c^4+1021c^3-463c^2+93c-6 .
 \end{aligned}
\]
They are checked both by the Sylvester resultant and by the
closed two-quadratic formula. After division by the displayed
common factor, a polynomial Bézout combination is one.
The quartic \(D\) is projectively rootless modulo \(11\) and \(Q_5\)
modulo \(17\), including the point at infinity. Thus over the
rationals the rank is **three for all \(c\ne0\) and all finite
rational \(f\)**, without any leading-pivot or rational height
restriction. A monic cubic exists precisely if \(m_3\ne0\), in
which case it is the unique line normalized; \(m_3=0\) is not
a new rational rank-degenerate branch.

At \(c=2,f=7\) the actual moment matrix modulo \(29\) is
\[
 L=
 \begin{pmatrix}26&28&15&13\\5&21&17&25\\20&7&15&15\end{pmatrix}
\]
with \(\mathbf{m}=(17,16,8,16)\), proportional to the cubic
on \(6,22,15\). In particular the leading cut is a \(29\)-unit.
The rational integer specialization \(c=2,f=7\) certifies
linear rank, not a fully split rational tableau.

## Remaining rational system

The free scalar inputs in the regular origin-root construction
can therefore be taken as \(c,f,\tau\) rather than \(c,g,R,d\).
First split the unique monic cubic above and choose the ordered
roles \(g,h,R\). The inner quadratic
\(y^2-cy+\tau(1+\omega y)\) must split into \(d,e\).
The earlier two-row head equations determine \(s_h=a+b,p_h=ab\)
on their nonzero determinant, and \(y^2-s_hy+p_h\) must split.
The physical distinctness, head pivot, actual singleton
reciprocal remainder and paired score guards remain required.
The individual affine phase at \(f,g,h\) follows already from
the second head equation, as explained in [Automatic phase](AUTOMATIC-PHASE.md).
Only after all remaining gates pass do the weighted-adjoint/old
decoder equations give the literal full-order tableau. Neither
the linear rank nor any of the split tests alone is sufficient.

## Exact modular cuts, including possible poles

Use primitive pairs \((C_N,C_D),(F_N,F_D)\) and homogenize
the jointly cleared minors to bidegree \((8,2)\) before
reducing at any prime below. A rational split \(U\) can be
represented by the product of three primitive binary linear
factors. It never reduces to zero, since the residual
polynomial ring is a domain. If the reduced minor vector
is nonzero, its line must be this reduced split cubic:
the integer minor vector is an integer multiple of the
primitive vector, and a nonzero reduction makes that
multiple a local unit. An all-zero minor reduction is
**retained**. In the nonzero vectors a degree drop is read
as one or more roots at infinity, not rejected. Repeated
roots are likewise allowed. Two independently implemented
split tests agree across the full affine/projective grids.

These are exclusions of the **finite residue of \(c\)** in
the projective line; none below purports to exclude a pole
of \(c\). Each exhausts every finite or infinite \(f\)
residue, and makes no integrality assumption on \(g,h,R\).

| Prime | Excluded finite residues of \(c\) |
|---:|:---|
| 13 | 7, 9, 11 |
| 17 | 4 |
| 23 | 5, 11 |
| 29 | 3, 19 |
| 31 | 20 |
| 37 | 9 |
| 41 | 13 |

In particular the entire rational slices \(c=1/2,1/3,3\)
are excluded (use 13, 13, 29 respectively); these are not
bounded searches over \(f\).

## Fully exhaustive anchored-unit exclusions

Let \(R_0=\mathbb Z[1/210]\). If **only** \(c,f,1-c,1-f\)
are \(R_0\)-units, the origin-root chart is already impossible,
even allowing arbitrary rational \(g,h,R,d,e,a,b\).
In the verified exact census their ordered distinct pairs
start at 140250 and survive the successive primes
\(11,13,17,19,23,29,31,37,41\) in counts
\(32763,6835,1040,272,54,5,3,1,0\).
The last rejected pair is \(c=25/21,f=-1/8\).
If the three outer cubic roots and their \(1\)-gaps are also
assumed units, the shorter sieve ends at \(29\). That version
uses leading, constant and value-at-one checks for a
nonzero minor vector; the stronger result does not use them.

List completeness uses a **published complete count**, not the
generation cutoff in the script. Theorem 1 and the table in
[von Känel and Matschke's primary paper](https://ems.press/content/serial-article-files/46551),
and the [authors' exact table and data](https://bmatschke.github.io/solving-classical-diophantine-equations/#data-for-s-unit-equations),
give precisely 63 positive primitive unordered classes
\(0<a\le b<a+b\) for this prime set (the first six prime-set
cases are attributed to de Weger). The replay independently
generates 63 distinct valid triples and verifies the \(S\)-unit
arithmetic of their transforms. Matching 63 valid distinct
classes to the theorem's cardinality is the exact stopping
argument; it is not a claim that an arbitrary finite integer
cutoff alone is exhaustive. Every signed solution is
represented by one of
\[
 \frac{a}{a+b},\quad\frac{b}{a+b},\quad
 \frac{a+b}{a},\quad\frac{a+b}{b},\quad
 -\frac ab,\quad-\frac ba .
\]
All six are distinct except the \(1+1=2\) orbit, which has
three, giving \(6\cdot63-3=375\). If one does not invoke
the published count, the exact computation is a certificate
for those 375 explicit inputs only.

This obstruction is strictly narrower than nonexistence of a
tableau over \(R_0\): a tableau in that ring could still have
nonunit anchor differences or occupy another architecture.

## Replay and scope of Lean

    python3 -B replay.py | diff -u exact-audit.txt -
    python3 -B replay.py /tmp/ERK10MovingOuterCore.lean
    lean /tmp/ERK10MovingOuterCore.lean

The small Lean source checks the projective rank factors and
complete \(f\)-residue exclusions. The scalar formulation, the
rational resultant/Bézout proof and the finite anchored-unit
census are independent exact mathematical/Python receipts.


The portable residue proofs were independently checked under
Lean 4.34.1, 4.35.0, 4.36.0 and 4.37.0-rc1. All reports list
only standard axioms (or none).
