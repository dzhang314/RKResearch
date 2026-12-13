# A paid constraint on the rank-\((5,8)\) primitive-residual witness

**Result.** The exact 11-row continuation called \(\mathbf D=0\) in the
[fixed-prefix rank-\((5,8)\) packet][witness] cannot extend to a real
19-stage tableau of order twelve in that branch unless
\(\mathbf b\odot\mathbf e=0\). In other words, every ordinarily weighted
stage of a surviving completion must have zero cubic primitive defect.
This is a restriction on that witness with \(\mathbf D\) identically
zero in the full completion, not a statement about all local solutions
or a change to the real ERK12 interval 19–20.

Use the same normalization as the witness: \(H_9\) is the literal
unit-clock [forward decoder][front], the original leading block is
\(\rho H_9\) with real \(\rho\ne0\), and the working matrix is
\(T=A/\rho\). Its clock vector \(\mathbf x\) has \(x_i=c_i/\rho\),
where \(\mathbf c=A\mathbf1\) and \(C=\operatorname{diag}(\mathbf c)\).
In the 11-row witness, \(x_{10}=1/4\), \(x_{11}=2/5\), and both
corresponding \(\mathbf e\) entries are zero. No assumption on the sign
of \(\rho\), or on the signs of the weights, is needed.

## 1. The paid equations force the active adjoint stages

Let \(E_j\) denote the true weight-vector span through grade \(j\)
(rooted size \(j+1\)), and use the established rank-\((5,8)\)
[backward and terminal flags][ledger]. Put
\[
 \boldsymbol\ell^{\mathsf T}\coloneqq
          2\mathbf b^{\mathsf T}\!(I-C)A-\mathbf b^{\mathsf T}\!(I-C)^2 .
 \tag{1}
\]
The flags give
\(\operatorname{Ann}E_{6+j}=\boldsymbol\ell\,\mathcal P_{3-j}(x)\)
for \(0\le j\le3\), viewing annihilators as vectors by transposition.
Here \(\mathcal P_d(x)\) means polynomials of degree at most \(d\)
evaluated at the physical normalized clocks. The actual
\(\boldsymbol\ell\) has at least five distinct clocks among its
nonzero coordinates. It vanishes at the literal terminal, whose
original clock is \(c_{19}=1\). As its grade is two, its clock moments
through degree nine vanish, at the grade budget \(2+9=11\).

Use \(\mathbf d,\mathbf e,\mathbf z\) and the scalar cubic \(P\) of
the rank-\((5,8)\) packet, of grades \(2,3,4\) for the vectors.
The pure product tests \(2+9,\,3+8,\,4+7\) give respectively
\[
 \mathbf b\odot\mathbf d=\boldsymbol\ell p_0(\mathbf x),\qquad
 \mathbf b\odot\mathbf e=\boldsymbol\ell p_1(\mathbf x),\qquad
 \mathbf b\odot\mathbf z=\boldsymbol\ell p_2(\mathbf x),\qquad
 \deg p_j\le j .
 \tag{2}
\]
Every vector product in these formulas is entrywise. Since
\(\mathbf d\) is supported at \(x=1/3\), the constant \(p_0\) is zero.
The true lower-grade relation
\((x_i-1)(z_i-x_i e_i/2)=2d_i/81\) then implies
\(\ell_i(x_i-1)(p_2(x_i)-x_i p_1(x_i)/2)=0\).
A polynomial of degree at most three vanishing at the five or more
active clocks is zero, so
\(\mathbf b\odot(\mathbf z-X\mathbf e/2)=0\), with
\(X=\operatorname{diag}(\mathbf x)\). This conclusion includes \(x=1\).
It forces the literal head weights \(b_2,b_5,b_7\) to be zero:
\(d_2\ne0\), and \(z_i-x_i e_i/2\ne0\) at 5 and 7.

The further paid tests \(2+2+7=11\) and \(2+3+6=11\) put
\(\boldsymbol\ell\odot\mathbf d\) in
\(\boldsymbol\ell\,\mathcal P_2(x)\) and
\(\boldsymbol\ell\odot\mathbf e\) in
\(\boldsymbol\ell\,\mathcal P_3(x)\).
The first product is zero since \(\mathbf d\) vanishes off one clock.
For the second, write \(\ell_i e_i=\ell_i q(x_i)\) with \(\deg q\le3\).

Now suppose \(\mathbf b\odot\mathbf e\ne0\). Then \(p_1\) in (2) is
a nonzero affine polynomial. At every \(\boldsymbol\ell\)-active
clock other than a possible root of \(p_1\), (2) makes
\(b_i e_i\ne0\) on each active stage. The true \(\mathbf D=0\)
relation gives \(e_i(e_i-P(x_i))=0\) at such a stage, also at \(x_i=1\):
on ordinarily weighted rows we have \(d_i=0\) and \(z_i=x_i e_i/2\),
so the displayed quadratic residual in [the witness][witness]
has exactly that value. Thus \(q=P\) at four or more distinct clocks,
and the two cubics are identical. Consequently every
\(\boldsymbol\ell\)-active row must have
\[
                           d_i=0,\qquad e_i=P(x_i).
 \tag{3}
\]

Checking (3) on the 11 literal rows leaves only rows 3, 4, and 6
eligible to be adjoint-active there. In particular
\(P(1/4)=-449/192\) and \(P(2/5)=34/75\), while the actual cubic
defects at rows 10 and 11 vanish. The terminal is also inactive.
There are at most ten candidate active rows, namely
\(3,4,6,12,\ldots,18\).
As \(\boldsymbol\ell\) has ten homogeneous clock moments,
Vandermonde interpolation on its at most ten labels makes the
sum of \(\ell_i\) at each label zero. Each active label therefore
requires at least two active rows. There are at least five labels,
so all ten eligible rows are active and they form exactly five
two-row fibers. In particular we have also identified *all* the
adjoint-inactive rows.

## 2. Ordinary quadrature cannot have the resulting nodes

At an active label where \(p_1\ne0\), (2) and (3) give
\(b_i=\ell_i p_1(x_i)/P(x_i)\) on the active rows there, with nonzero
denominator. Those two weights have zero pooled mass. The active
rows can thus contribute at most one ordinary quadrature site,
namely the possible root of \(p_1\). Among the nine inactive rows,
2, 5, and 7 have already been shown to have zero ordinary weights.
The six remaining rows are \(1,8,9,10,11,19\).
Hence in the original physical clock the pooled ordinary quadrature
has support contained in
\[
 \left\{0,\rho/4,2\rho/5,\rho/2,\rho,1\right\}
       \ \cup\ \{\text{at most one additional clock}\}.
 \tag{4}
\]

Suppose there were fewer than five distinct candidates in (4) other
than 0 and 1. If \(N\) is their monic nodal polynomial, the exact
quadrature of \(t(1-t)N(t)^2\) would have zero right-hand samples
but strictly positive integral. Its degree is at most ten.
Therefore there are exactly five distinct nonendpoint candidates,
and all four listed dilated nonendpoint candidates belong to them.
This argument allows candidates outside \([0,1]\) and signed or zero
weights; the test polynomial vanishes on the candidates regardless.

Now \(\deg N=5\). By testing \(t(1-t)N(t)q(t)\) for
\(\deg q\le4\), which has degree at most eleven, \(N\) is the unique
monic quintic orthogonal to \(\mathcal P_4\) for \(t(1-t)\,dt\).
Uniqueness follows by testing the difference of two such monic
quintics against itself. All five roots lie in \((0,1)\):
otherwise the product of the sign-changing interior factors would
have degree at most four and its product with \(N\) would have one
nonzero sign in the weighted integral. Thus (4) gives the 7-node
Lobatto hull. Its node masses must in fact be positive, regardless
of raw weights: isolate an interior node by \(t(1-t)\) times the
squares of the other four interior factors, and isolate the endpoints
by \((1-t)N(t)^2\) and \(tN(t)^2\), respectively. All tests are
paid through degree eleven.

An integer representative of the same orthogonal line is
\[
 J(t)\coloneqq (2t-1)\bigl(33(2t-1)^4-30(2t-1)^2+5\bigr).
 \tag{5}
\]
Its five exact moments are checked directly by integration of
monomials in the replay. From (4), \(J(\rho/4)=J(\rho/2)=0\).
But \(J(t)\) and \(J(2t)\) have the full degree five modulo 5,
with respective leading residues 1 and 2; their residues are
\(t^5+2\) and \(2t^5+2\). The first residue plus twice the second
is 1. Thus the resultant is nonzero modulo 5, hence nonzero
over the integers, and they have no common real root. This is a
contradiction and proves the stated necessary vanishing.

## Replay and scope

From this packet's directory, with SymPy installed:

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B verify.py ../erk12-nine-row-first-profile-departure/verify.py \
  ../erk12-nine-row-rank-five-eight/verify.log
~~~

The script reads the pinned literal coefficient data, computes the
support comparison by matrix multiplication, and checks the quintic
moments and prime-5 coprimality. It does not enumerate rooted trees.
The use of the paid flags, the adjoint count, and the resulting
quadrature argument are written mathematics. The case
\(\mathbf b\odot\mathbf e=0\), other \(\mathbf D=0\) continuations,
and the \(\mathbf R=0\) histories remain open here.

[witness]: ../erk12-nine-row-rank-five-eight/README.md#3-exact-continuations-in-both-cases
[front]: ../erk12-twenty-f9-r4-radau-eleven/profiles.py
[ledger]: ../erk12-nineteen-high-pure-rank/README.md#1-adjoints-and-exact-degree-caps
