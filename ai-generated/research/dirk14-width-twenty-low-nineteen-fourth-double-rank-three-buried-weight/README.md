# The low fourth double at reverse core rank three needs an early buried weight

## Exact scope and conclusions

Take an original real ordinary lower triangular 20-stage Runge–Kutta
tableau of order fourteen with genuine ranks
\[
 (e_6,e_7,e_8,e_9,e_{10},e_{11},e_{12})=(12,14,15,16,18,19,20).
\]
Grade is rooted size minus one, and \(M_j=\operatorname{Ann}E_{13-j}\).
Work in **original reflected physical chronology**: \(Y\) is the
diagonal clock \(1-c\), \(N\) is the transpose of \(A\) with both
indices reversed, and \(v\) is the reversed ordinary weight.
Assume the largest \(Y\)-invariant subspace \(U\) of \(M_4\)
has dimension three. In the causal quotient by \(U\), write \(a,b\)
for the first two **distinct nonzero clocks with an actual nonzero
retained scalar entry**, in order of their first such rows.

* Through \(b\)'s witness every nonzero head entry is at a nonzero
  scalar row of label \(a\) or \(b\), and both those witnesses have
  nonzero head.
* There is a proper clock \(\sigma\notin\{a,b\}\) with an actual
  nonzero *raw* weight at a deleted pivot strictly before \(b\)'s
  witness. This omitted local input has nonzero slope under the
  projected advance. Every retained \(\sigma\)-row through \(b\)
  is both scalar- and head-silent. In particular a candidate with
  no such hidden input is impossible.
* Separately, if the actual \(M_3\) is clock invariant, the
  intermediate \(M_3\) quotient has one extra \(U/M_3\) pivot \(j\)
  at that same \(\sigma\), with nonzero **intermediate** scalar
  entry. This pivot follows a distinct proper **raw weighted**
  clock, and precedes \(b\). If \(U\) is supported on only this one
  clock, then \(j\) is strictly between the true retained first
  and second proper witnesses. Its raw entry need not itself be
  nonzero if the intermediate quotient has removed other
  \(\sigma\)-pivots.

These are necessary chronological reductions, not exclusion of
the entire rank-three core or fourth-double tuple. No positivity
of individual weights, special terminal clock, or monotonicity
of stage clocks is assumed.

## 1. Pay the actual quotient bands

The original reflected primitive discrepancy
\[
 R(P)=N(v P(Y))-v(JP)(Y),\qquad JP(x)=\int_0^x P(t)\,dt ,
\]
belongs to \(M_{m+1}\) for \(\deg P\le m\), by the original
quadrature and rooted adjoint identities of the
[rank ingress](../dirk14-width-twenty-original-terminal-rank-ingress/README.md).
Here and below \(vP(Y)\) means entrywise clock multiplication.
Full \(E_{12}\) gives \(R(1)=D_1=0\). Write
\(D_j=R(x^{j-1})\). Both \(N\) and \(Y\) advance each true
adjoint space by one. In particular the ranks of
\(M_2,M_3,M_4,M_5,M_6,M_7\) are \(1,2,4,5,6,8\).

For clarity, the weighted two-/three-detector noninvariance
argument uses the following precise budgets. If \(M_j\) is
clock invariant, eliminate its earliest pivots locally. Each
local direction kills the constant vector, so the retained
scalar quadrature is still exact through degree thirteen.
For \(j=4,5\) take the first \(t=2\) distinct proper weighted
witnesses, and for \(j=6\) take \(t=3\) of them. They exist by
the positive integral of \(x^2\) times the square of the
product of all proper labels if fewer are present. Use the
\(t\)-dimensional input space
\[
                x\prod_{r=1}^{t}(x-x_r)\mathcal P_{t-1}.
\]
Its actual scalar input vanishes through the last witness,
including every weighted origin and repeat. Its projected
primitive discrepancy is in the projection of \(M_{j+1}\):
the original discrepancy has degree at most \(2t\), and
the advance of an omitted input in \(M_j\) lies in \(M_{j+1}\).
On the \(t\) witnesses the primitive values have rank \(t\).
Otherwise a nonzero input has primitive with double zeros at
\(0,x_1,\ldots,x_t\) of degree at most \(2t+1\), impossible.
This contradicts the exit dimension, one for \(j=4,5\) and
two for \(j=6\). Thus all three spaces are noninvariant.

Choose \(\xi\) in the one-dimensional complement of \(U\) in
\(M_4\), orthogonal to \(U\). The true unit clock gains give
\[
             M_4=U+\mathbb R\xi,\qquad
             M_5=U+\xi\mathcal P_1(Y),\qquad
             M_6=U+\xi\mathcal P_2(Y).
\]
Since \(YM_3\subset M_4\), any nonzero moving coefficient
in \(M_3\) would put \(Y\xi\) in \(M_4\), making \(M_4\)
invariant. Consequently \(M_2\subset M_3\subset U\).

Let \(\pi,E,Q=I-E\pi\) be earliest-pivot elimination, zero
reinsertion and the resulting projection onto \(U\).
All commute with the corresponding clock; both the projection
and insertion respect chronology. Put \(X\) for the retained
clock, \(N'=\pi NE\), \(v'=\pi v\), \(h=\pi\xi\).
This is a causal linear test, **not** an assertion of a
smaller full order-fourteen tableau. The retained sum of
\(\pi z\) equals the original sum of \(z\), since \(Qz\in U\)
kills it. Thus retained integration uses the genuine scalar
moments. The head \(h\) has at least four distinct effective
labels: otherwise the band of \(\xi\) through degree two would
be invariant modulo \(U\) by interpolation, making \(M_6\)
invariant. In particular the polynomial multipliers of degree
at most two below are unique. For \(u\in U\) define
\[
         L(u)=[x]\bigl((\pi Nu)/h\bigr),
\]
meaning the coefficient of \(x\) in the unique affine
multiplier, **not** pointwise division by possibly zero head.
This is well-defined by \(NU\subset M_5\), and \(L(M_3)=0\)
by \(NM_3\subset M_4\).

## 2. Two actual scalar determinations and the narrow fourth-debut budget

The actual primitive correction is \(N'\pi-\pi N=-\pi NQ\).
For \(m=4,5\), \(\deg P\le m,\deg S\le m-4\), this gives
\[
        N'(v'P-hS)-v'JP\in h\mathcal P_{m-3}(X).
\tag{1}
\]
Before projection the scalar discrepancy lies in \(M_{m+1}\),
and \(N(\xi S)\) is in that same band by true advances.
The added quotient term is in \(\pi NU\subset h\mathcal P_1\).
Through degree four, the scalar discrepancy thus has affine
head multiplier. At least four distinct proper weighted
retained labels exist: otherwise the nonzero polynomial
\(x^2\prod (x-x_i)^2\) of degree at most eight would have
zero quadrature and positive integral.

Set \(P_0=x(x-a)(x-b)\). Both \(v'P_0\) and \(v'xP_0\)
are zero through \(b\)'s witness, including at every origin.
The two primitive evaluations at \(a,b\) have the
[exact determinant](../dirk14-width-twenty-rank-nineteen-reverse-core-four-exclusion/README.md#1-a-rank-one-projected-scalar-error-cannot-pass-two-physical-pivots)
\(a^3b^3(a-b)^3/120\) in this basis. In particular neither
row of evaluations is identically zero, so the witnesses
have \(h\ne0\). If any \(h\)-live retained row through \(b\)
has zero scalar entry or clock zero, each corresponding
affine multiplier in (1) must vanish at its actual clock
\(\rho\): its numerical advance and its scalar target are
both zero there. The forced coefficient equation is
\(R_0=-\rho R_1\) for a multiplier \(R_0+xR_1\), independently
for both probes. Its image on this two-dimensional input
space then has rank at most one. A nonzero input in its
kernel contradicts the determinant just computed. This
excludes all such head-live rows, whether literal origins,
later origins, or head-only rows at proper clocks.

Let \(K_T=YT-TY-T^2\), using the clock appropriate to the
operator \(T\). The true scalar formula is
\[
                  K_N(vP)=(Y-N)R(P)-R((x+J)P).
\]
The projection correction is exactly
\[
  K_{N'}\pi-\pi K_N
      =\pi(-YNQ+NQY+NQN+N^2Q-NQNQ).
\tag{2}
\]
Hence through degree four the projected scalar commutator
lies in \(h\mathcal P_2(X)\), since every added term is
in \(\pi(NU+YNU+N^2U)\subset\pi M_6\).

If \(L(Q(vP_0))=0\), the single primitive residual for \(P_0\)
would lie in \(h\mathcal P_0\), because \(R(P_0)\in M_4\)
and \(NQ(vP_0)\in M_4\). For that same input only, (2)
then gives a commutator in \(h\mathcal P_1\):
\(YNQ(vP_0),N^2Q(vP_0)\in M_5\), the other added
terms are in \(NU\subset M_5\), and the original
commutator on a cubic lies in \(M_5\).

These are exactly the independent scalar/marked inputs for
[the reconstructed four-debut contradiction](../dirk14-m4-two-core-chronology/README.md#2-reconstructing-the-four-debut-contradiction-with-just-those-reads):
ordinary/marked primitive (1), degree-four commutator
\(h\mathcal P_2\), and the two smaller budgets on \(P_0\)
alone. They give the third explicit diagonal by the two
roots of its affine commutator multiplier, and the fourth
by the three roots of its quadratic one. Its strict marked
cuts use \(x\)-anchored scalars, charge every earlier
head-only label or split weighted ratio, and do not read
the scalar or clock at a particular literal origin. Thus
we invoke only the indicated chronological algebra, not
that parent's terminal-one, physical width or \(D_2=0\)
premise. It follows that
\[
                         L(Q(vP_0))\ne0 .
\tag{3}
\]

## 3. Distinguish a raw hidden source from a silent retained row

Decompose \(U\) over its actual numerical clock blocks;
write \(Q_\sigma v\) for the \(\sigma\)-local piece of \(Qv\).
As \(Q\) commutes with the clock, (3) is the sum of
\(P_0(\sigma)L(Q_\sigma v)\) over these blocks. Thus some
\(\sigma\notin\{0,a,b\}\) satisfies \(L(Q_\sigma v)\ne0\).
More generally any \(u\in U\) with \(L(u)\ne0\) must start
strictly before \(b\)'s witness: if not, the quotient
advance at the earlier \(a\) witness vanishes by causality,
and at \(b\)'s witness it vanishes too. Indeed the first
nonzero coordinate of any member of \(U\) must be a
deleted pivot: every earlier coordinate is zero, and
a retained coordinate evaluation is a linear combination
of the earlier pivot evaluations on \(U\). The witnesses
are retained, so the start cannot coincide with \(b\).
For the particular vectors used here one can also use
that their support clock \(\sigma\) differs from both
\(a,b\). The two nonzero witness heads
would force two zeros of an affine multiplier, contradiction.

The first nonzero coordinate of \(Q_\sigma v\) is necessarily
one of the actual deleted pivots: an earlier retained
coordinate of \(Q_\sigma v\) only uses deleted raw pivot
values through that coordinate. At a deleted pivot one
has \(Qv=v\). Thus that coordinate carries a genuine
nonzero **original** weight, at \(\sigma\) before \(b\).
No retained row of clock \(\sigma\) through \(b\) can
be scalar-live by firstness of the labels \(a,b\); none
can be head-live by the determinant restriction in §2.
This is a buried original weight, not a head-only
projected occurrence or a claim about the final pool.

## 4. Separate refinement when the actual third space is invariant

Assume now \(K=M_3\) is clock invariant. Its codimension
one in \(U\) leaves exactly one local line of \(U/K\).
The nonzero \(L\) vanishes on \(K\); the line is at the
same \(\sigma\) as in §3. Use chronological elimination
first by \(K\), and then by its remaining projected
\(U/K\) line. These delete exactly the same pivot
positions as direct elimination by \(U\): restrictions
of the coordinate evaluation functionals to \(K\) show
that each first rank-increase position for \(K\) is
also a first rank-increase position for \(U\); the
remaining independent evaluation is the earliest
nonzero position of the residual line. Both procedures
subtract the unique member of \(U\) matching all its
pivot values. Denote this sole extra position by \(j\).

The class of \(Q_\sigma v\) in \(U/K\) is nonzero.
Consequently the intermediate scalar \((\pi_K v)_j\)
is nonzero, as it is the coefficient at that sole
remaining deleted pivot. Lift \(U/K\)'s generator
by subtracting its \(K\)-pivot component, so that it
starts at \(j\). Its slope is nonzero, hence \(j\)
precedes \(b\) by the same two-witness argument.
This proves intermediate scalar liveness, not an
assertion that the raw value at \(j\) is nonzero.

If no distinct proper raw weighted clock had occurred
before \(j\), then through \(j\) every nonzero raw
weighted label would be \(0\) or \(\sigma\). The actual
inputs \(vY^2\) and \(\sigma vY\) agree on that entire
prefix. By causality, at every \(\sigma\)-row there,
\[
                       D_3-\sigma D_2=\sigma^3 v/6 .
\]
The \(\sigma\)-localization of \(6(D_3-\sigma D_2)/\sigma^3\)
belongs to \(K\), using the genuine \(M_3\) and its
clock invariance. It matches the raw \(v\) on the
whole \(\sigma\)-prefix through \(j\). The causal
intermediate elimination would give
\((\pi_K v)_j=0\), a contradiction. This establishes
the distinct preceding actual weighted clock. When
\(U\) has no other clock block, that preceding clock
is still weighted at its same physical location in
the full quotient, so the witness for \(a\) precedes \(j\).

## 5. An exact consequence for normalization, not a further exclusion

The preceding reads do not require a literal reflected
origin. A retained origin can have nonzero scalar
weight only with zero head in the prefixes at issue.
For comparison, one may adjoin a synthetic earliest
origin (scalar 1, head 0, zero scalar-functional
coefficient, initially zero row and column) and fix the
two primitive reads for \(1,x\). Write
\(q_j=\pi NQ(vY^j)=h(\alpha_j+\mu_j X)\), extended
by zero there. If \(s\) is the retained witness for \(a\),
add
\[
            q_0 e_o^\mathsf T+
          (q_1/a)(e_s^\mathsf T/v'_s-e_o^\mathsf T).
\]
The second summand is causal because \(q_1=0\) strictly
before the first nonzero \(Xv'\) by the original
\(D_2\in U\); all genuine weighted origins have \(Xv'=0\).
The slopes of the resulting scalar \(x^2,x^3\) residuals
are respectively \(\ell_2=a\mu_1-\mu_2\) and
\(\ell_3=a^2\mu_1-\mu_3\), since the original residuals
project from \(M_3,M_4\). With \(h(X-a)=0\) strictly
before \(b\), the causal tilt \(h(X-a)\lambda\) can use
the synthetic origin and the actual witnesses at \(a,b\)
with \(\lambda(v')=\lambda(Xv')=0\) and
\(\lambda(X^2v')=-\ell_2\). Its scalar \(x^3\) effect
has slope \(\lambda(X^3v')=-(a+b)\ell_2\).
Thus the resulting \(x^3\) slope is **not** zero:
\[
              \ell_3-(a+b)\ell_2
       =-(\mu_3-(a+b)\mu_2+ab\mu_1)=-L(Q(vP_0)).
\]
This is why a normalization which makes the cubic
discrepancy constant does not automatically pay the
next constant discrepancy. No changed matrix is
claimed to be an order-fourteen Runge–Kutta method.

## Verification boundary

The supplied manifest pins the original reflected ingress,
the exact two-evaluation determinant, and the specific
four-debut proof and its arithmetic. This is a written
structural restriction with no new numerical or Lean run.
