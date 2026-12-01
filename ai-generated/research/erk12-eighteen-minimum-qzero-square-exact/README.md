# Minimum ERK12 Q-zero: compact square ranks, exact interval check

This is a separate finite arithmetic research packet. It does not alter
the original independent early-numeric-zero six-minor certificate or
the separate no-earlier-zero proof. It supplies a shared, smaller
4-by-4 rank format for binding both real cases in Lean later.

- `early_rank_replay.py` checks all 20 ordered distinct completed-root
  pairs at both 181 and 491, using the two constant contacts and four
  cubic pencil minors. At six argument values per pair it checks the
  rank relative to the original five quotient equations plus cross
  contact, and independently checks cubic determinant interpolation.
- `interval_replay.py` checks both actual real square ranks by exact
  outward-rounded integer arithmetic on exhaustive 55-place boxes.
  There is no assumption about real method variables being rational.
  The exact code separately checks root signs and disjointness.
- Use Python 3 with the standard library only. Neither check is a Lean
  proof of the original tableau exclusion on its own.

## Early numeric zero: rank reduction of the original six minors

Let P be the degree-at-most-four opening polynomial. On all five fixed
D-roots the actual first pencil `J(XP)(x)=k x(x−a)P(x)` holds when
the prior exterior numeric zero pays the affine quotient's anchor.
The true second completion pays the same exact F7 primitive cross as
in the original early-zero six-minor certificate. Evaluate the five
quotient coefficients on the five roots; this multiplies those rows
by an invertible Vandermonde, so no loss of kernel or rank. The row
at x=a is the constant contact `J(XP)(a)=0`. This and the second
cross give two independent constant rows (coefficient columns 0,1).
After Cramer's rule the kernel has dimension three. In this kernel the
four rows x≠a make a 4-by-3 affine-in-k pencil. The four 3-by-3 minors
are cubics and have a 4-by-4 coefficient matrix. Both split primes
prove its rank four (and the constant pivot unit) at every ordered
pair. Thus no k can annul all four cubics on the original field.
This uses an integral coefficient matrix minor after lifting the
unit pivot, and does not require reducing k itself.

## No earlier numeric zero and shared sampled rank

The other chronology pays the original p=−1 scalar anchor and its
vanishing first primitive. The three constant rows now include
`J(P+P(0)D)(a)=0`; columns 0,1,2 are the exact pivot. The two
remaining free coordinates u,v give four homogeneous cubic triple
minors of the first affine fit on the four roots excluding a.
The later zero, if any, does not affect the shared second cross.

In both cases retain the pivot determinant as the common free
coordinate of each Cramer basis vector. Use negative substituted
pivot determinants for its leading coordinates. This clears
divisions from all interval computations. The early pencil is
homogenized as `u F−v U`; the no-earlier cubics already have
homogeneous kernel coordinates. Their cubic dimension is four.
The sampled columns use `(u,v)=(1,0),(1,1),(1,−1),(0,1)`;
the linear change from monomial coefficients is invertible.
The integer interval code checks pivot and sampled-square
nonsingularity on all 20 ordered pairs separately by branch.
All unknown method coordinates remain exact real quantities;
only expressions in the five fixed model abscissae are boxed.
