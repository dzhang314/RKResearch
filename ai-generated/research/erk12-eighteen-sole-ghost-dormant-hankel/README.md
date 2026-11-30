# Two-ended dormant Hankel obstruction for the sole-ghost cubic room

**Result.** The remaining real sole-internal-ghost width-eighteen
ordinary ERK12 chart cannot have \(f_3=3\). In combination with
the [cubic-square reduction](../erk12-eighteen-sole-ghost-cubic-square/README.md),
this leaves only \(g=2,d=d_2e_2,f_6=7,f_4=4,f_3=2\) among
all-live-except-one internally zero output tableaux at width eighteen.
The previously closed sole-origin and \(f_6=6\) charts are separate.
This does not treat two or more zero weights and is not an
unrestricted nineteen-stage floor.

Here grade is rooted tree size minus one. For the present
\(f_3=3\) chart we already have the following exact facts:
* The only ghost is the actual row 2, \(e_2\in F_2\), and
  the living head \(w\) has actual \(w_2=0\).
* \(F_4=\mathbb R e_2+wP_2(c),\ F_5=\mathbb R e_2+wP_3(c)\).
  The true backward ranks give \(bA=bY,\ L_5=B wP_3\) and
  \(h=2bYA-bY^2=Bw\), up to row/column identification.
* There are five distinct effective head clocks \(\lambda_i\),
  each on two living rows of opposite weights and the same
  nonzero \(w_i\). The other seven living rows have \(w=0\)
  and are the seven actual singleton Lobatto rows, the literal
  physical endpoints 0 and 1 and the five interior roots of
  \(D=L'_6/42\). Their weights are the actual Lobatto weights.

All this is a consequence of the cubic-square reduction and its
[sole-ghost ingress](../erk12-eighteen-sole-ghost-seven-live-defect/README.md).
The ten head rows and seven dormant rows remain physically distinct
throughout this proof, even if their clocks coincide.

## 1. Exact order-four scalar action on the actual dormant block

Write \(H(X)=\prod_{i=1}^5(X-\lambda_i)\). On scalar polynomials of
degree at most five define the genuine functional
\[
              \mathcal L(f)=\sum_i
                          \frac{f(\lambda_i)}{w_i H'(\lambda_i)} .
\]
At degree four let
\[
      W=\{ f\in P_4 : \mathcal L(f)=\mathcal L(X f)=0\}.
\]
These are exactly the degree-four scalar inputs whose five head
values can be cleared by a genuine pure \(wq(c)\), \(q\in P_2\).
Indeed interpolate the samples \(f(\lambda_i)/w_i\) in degree at
most four. Its coefficient of \(X^4\) is \(\mathcal L(f)\),
and of \(X^3\) is \(\mathcal L(X f)-(\sum_i\lambda_i)\mathcal L(f)\).
The ghost can independently be cleared by \(e_2\), of actual grade
two. Thus \(f(c)-wq(c)-f(c_2)e_2\) is a true grade-four pair
with model \(f\), supported only at the actual dormant rows,
and reads exactly \(f(\xi)\) there.

Let \(M\) be the literal submatrix of \(A\) on the seventeen
living rows, and \(A_S\) its even smaller literal submatrix on the
seven dormant rows, in their original physical order. Applying
the **original** \(A\) to the just constructed true pair gives
the exact scalar values \(J f(\xi)=\int_0^\xi f\) at all dormant
rows: its grade-five pure remainder lies in \(F_5\), which is zero
on those coordinates. Since the input is supported on the actual
dormant rows, these numerical advances are exactly \(A_S f(c_S)\).

There is a separate true reflected identity on the very same inputs:
the weighted dormant reverse gives values \(J_R f(\xi)=\int_\xi^1 f\).
Let \(B_L\) be the living weight diagonal and use
\(\widetilde A=B_L^{-1}M^{\mathsf T}B_L\) only as a numerical
operator, strict in the reverse physical order. For the scalar
degree-four part, express \(f\) in \(Y=1-X\); the original paid
backward residuals \(bY^k A-bY^{k+1}/(k+1)\), \(0\le k\le4\),
lie in \(L_5\) and vanish at dormant rows (at \(k=0\) the
residual is identically zero). After dividing by the living
weights this gives the stated scalar primitive there. The
head correction in that input costs nothing at a dormant output:
\(h q(c) A\in L_5\) for \(\deg q\le2\), because \(h\in L_2\)
and the two marks and one advance are paid. Its living division
is precisely \(\widetilde A(wq(c))\); the ghost has zero \(h\).
It vanishes on all dormant outputs. The removed ghost never
occurs as a reverse donor by definition of the living matrix.
Thus the genuine numerical reverse values on the dormant part
are exactly \(B_S^{-1}A_S^{\mathsf T}B_S f(c_S)\), with the
right primitive as claimed.

Neither operator is asserted to be an order-twelve smaller
tableau. The argument has used just the actual grade-four input
and the grade-five forward and backward residuals.

## 2. Two first and two second actual interior reads

Let \(\xi,\eta\) be the first and second *physical* interior
dormant clocks going forward, and \(\zeta,\chi\) the first and
second going backward. They are four distinct fixed interior
Lobatto roots; the remaining one has its own physical position.
Write \(J_a\) and \(R_a\) for the \(P_4^*\) rows of the left and
right integrals at \(a\), and \(E_0,E_1\) for scalar evaluations
at 0 and 1. The only dormant predecessor of \(\xi\) is the
literal origin. The only dormant predecessor of \(\zeta\) in
reverse is the literal terminal. Thus for actual scalars
\(\alpha,\beta\) (the corresponding physical coefficients),
\[
       r=J_\xi-\alpha E_0,\qquad
       s=R_\zeta-\beta E_1
\]
belong to the annihilator of \(W\). This is the two- or
lower-dimensional span of \(\mathcal L,\mathcal L X\) by its
very definition. In fact \(r,s\) are independent: test on
\(X(1-X)\) and \(X^2(1-X)\), which kill both endpoint evaluations.
The ratios of their second and first readings are the averages
of \(X\) under the positive weight \(X(1-X)\), restricted
respectively to \([0,\xi]\), \([\zeta,1]\). The first is
strictly below the full interval average \(1/2\), and the
second strictly above, since \(0<\xi,\zeta<1\).
This uses real order only on the fixed model intervals;
it does not order the numerical \(\xi,\zeta\) relative to
one another. Hence \(\operatorname{Ann}(W)=\operatorname{span}(r,s)\).

At the second forward interior read \(\eta\), any \(f\in W\)
vanishing at \(0,\xi\) has zero true forward advance. On the
three-dimensional test space \(f=X(X-\xi)p,\ p\in P_2\), this
requires \(J_\eta\) to belong to the span of the restrictions
of \(r,s\) there. Write a vertical bar for the row restricted
to the three monomial multiples of \(X(X-\xi)\), called \(U_+\).
Thus
\[
   \det(J_\xi|_{U_+},\,R_\zeta|_{U_+}-\beta E_1|_{U_+},\,
                                            J_\eta|_{U_+})=0 .
\]
It is independent of \(\alpha\), since every test vector
vanishes at 0. The reverse second read gives in the same way
on \(U_-=(1-X)(X-\zeta)P_2\):
\[
   \det(J_\xi|_{U_-}-\alpha E_0|_{U_-},\,R_\zeta|_{U_-},\,
                                            R_\chi|_{U_-})=0 .
\]
Here all tests vanish at 1, and this equation is independent of
\(\beta\). Each determinant necessity remains valid if its
two restricted rows happen to be dependent. Their coefficients
of \(-\beta,-\alpha\) are both nonzero for all actual fixed-grid
chronologies, by the split-prime calculation below. Consequently
these are exact **linear** equations determining \(\alpha,\beta\)
in the algebraic field of the fixed grid.

## 3. A Hankel shift must have zero four-by-four determinant

Represent rows of \(P_4^*\) by their readings on \(1,X,\dots,X^4\).
The two rows \(\mathcal L,\mathcal L X\) in \(\operatorname{span}(r,s)\)
have entries \(m_0,\ldots,m_4\) and \(m_1,\ldots,m_5\) for
\(m_j=\mathcal L(X^j)\). Thus the right four-entry truncation of
the first equals the left four-entry truncation of the second.
This makes the four columns (or, equivalently, rows)
\[
          r_{\rm right},\ s_{\rm right},\
          r_{\rm left},\ s_{\rm left}
\]
linearly dependent: express the two moment rows in the basis
\(r,s\), subtract the two truncations, and use that their
coefficient tuple is not zero (the moment rows span the
already two-dimensional \(\operatorname{Ann}(W)\)).
This argument also applies if the shared truncated vector
itself is zero. Therefore this four-by-four determinant is zero.

## 4. Exact finite obstruction

Take split prime 239. The five roots of \(D\) reduce to
\(\{61,99,120,141,179\}\), distinct, with leading coefficient
a unit and with endpoints 0 and 1 not roots. For every one
of the 120 possible ordered four-tuples
\((\xi,\eta,\chi,\zeta)\) of distinct roots, the scalar checks
do the following:
1. Compute \(J_a(X^k)=a^{k+1}/(k+1)\) and
   \(R_a(X^k)=(1-a^{k+1})/(k+1)\) for \(0\le k\le4\).
2. Restrict these rows by \(X(X-\xi)\) or \((1-X)(X-\zeta)\),
   and solve the two linear determinant equations above.
   The respective products of the 120 forward and 120
   reverse denominators are both 145 modulo 239.
3. Form the shift-overlap determinant from the resulting
   \(r,s\). The product of its 120 values is 109 modulo 239.

All three products being nonzero checks every chronology.
There is no physical-clock ordering substitution; the unchosen
root is simply the interior middle row. Every denominator
in use in the test is a unit at the split prime, including
the two just checked linear determinant denominators and
the small integration integers. The five true algebraic roots
can be reduced at a place above 239 (the leading coefficient
is a unit), and remain distinct, exhausting this residue set.
An exact zero would have reduced to zero. This contradicts
the necessary Hankel determinant and finishes the chart.

Run `python3 replay.py` and `lean Certificate.lean` in the
current directory. The independent exact Python and all four
stock Init builds check the finite split and arithmetic table.
The grade-four masking, physical reverse action, and rank
argument are the written proof above, not a new pinned native
rooted-order theorem.

The actual obstruction depends only on the displayed quartic
and backward flags and the five-pair dormant geometry, not
on \(f_3=3\) separately. It can therefore also be used to
exclude any \(f_3=2\) subchart in which those same hypotheses
are established. It does not automatically replace a head
triple or a missing dormant singleton by one scored row.
