# Two actual 17-stage real-algebraic DIRKs of exact order twelve in the zero-bridge 8+9 family

The two tableaux are defined by `two.py:evalf(...,keep=True)` and
`actual.py:actual`, at the respective **unique real algebraic point**
in each rational box below. This is an exact literal-by-formula:
old rows, new rows, weights and chronological order are fixed. It
improves the previous order-eleven eight-plus-nine testbed, not the
known real upper bound of 15 for order 12 or 18 for order 13. Both
first fail the same genuine order-13 tree.

## Scalar chart, interval certificate, and rows

Keep the Boole eight-old Hermite compression, the cubic B, F=B²,
sigma=F', and the nine-new chronological formula of
[`../dirk13-eight-plus-nine-hermite`](../dirk13-eight-plus-nine-hermite/README.md),
now scaling the old tableau by s (so B=X(X-s)(X-3s/2) and the degree-k
decoder row is multiplied by s^(−k)). Let r=1/2 and vary t. Use
five distinct symmetric squared radii 1,r²,t²,u²,v² in z=(2x−1)².
Choose u,v positive with u<v such that, for
L(z^k)=1/(2k+1), the monic quadratic (z−u²)(z−v²) times
(z−1)(z−r²)(z−t²) has L(H)=L(zH)=0. This is a 2×2 linear solve
followed by the positive square roots. The ten symmetric x-site
cardinal weights are nonzero and exact through degree 13: divide
the even (in 2x−1) part by the nodal quintic and use those two zero
moments, while odd parts integrate and sum to zero. The only live old
row is the origin. The new clocks in **forward order** are

    (1−r)/2, (1−v)/2, (1−u)/2, (1−t)/2, (1+t)/2,
    (1+u)/2, (1+v)/2, (1+r)/2, 1.

The analytic equations (f,e)=0 are defined below and in `two.py`.
`actual.txt` gives 69-digit decimal centers (finite decimals, hence
rational) for two disjoint boxes with radius 10^−61 on each axis.
Approximate centers are (s,t)=(0.397251875685769,0.562774747835215)
and (0.618012641359171,0.483452944613106). Python-FLINT Arb's
outward rounded balls track the functions and both first derivatives.
The derivative of each solve is a solve M dx=db−dM x with a
rigorously invertible interval M. Divisions exclude zero and positive
square-root branches are tested throughout. For a fixed dyadic
preconditioner C (midpoint of the inverse central Jacobian), the
strict sup-norm bounds are

    ||I−C D(f,e)(box)|| < 1/2,
    ||C (f,e)(center)|| < radius/2.

The associated map x↦x−C(f,e)(x) strictly maps the closed real box
into itself and is a contraction. C is invertible (also follows from
the first inequality), so Banach's theorem gives a unique zero in the
box. All chart operations are rational functions and specified real
algebraic roots. Its isolated solution in a rational box is algebraic
(equivalently by real-closed-field quantifier elimination). This is not
an inference of equality from an approximately vanishing residual.

## Two scalar equations finish the 14+2 projected reads

Use the predecessor's W_j=w(1−x)^j, G, lower block N and 15 causal
variations. Write y=1−x, J3=NᵀW3−W4/4, H0=NᵀG,
J4=NᵀW4−W5/5, H1=Nᵀ(yG), and T=(B,xB,x³B). The 14 equations are

    J3,H0 perpendicular to B, xB, x³B, x⁴B;
    J4,H1 perpendicular to T.

Sigma is killed automatically, by N sigma=F and exact scalar integration
by parts; since sigma/B is quadratic of nonzero leading coefficient,
the first group kills B P4 and the second B P3. (P_d denotes degree ≤d.)
Choose the displayed 13 rows and 13 columns in `two.py` to solve a
13×13 subsystem, setting the other two variations to zero. The residual
of the one remaining row is f. Its pivot minor is certified nonzero
throughout each box.

On the last four new indices 5,6,7,8 put h₂ equal to the third divided
difference of g=G/w in the y-ordinate. At columns 5,6,7 the functional
G−h₂ W3 is a weighted polynomial of degree at most two on all remaining
rows: therefore E=H0−h₂ J3 there is *already fixed* by the original
three adjoints, before the 13×13 correction. Our second scalar e=0 is
the vanishing second divided difference of E/G at indices 5,6,7
(cleared by a nonzero gap product). At a common root of f,e, both J3,H0
vanish at the terminal and kill B P4, as do G,yG. Since an affine
polynomial is fixed at indices 6,7, the relation e=0 leaves E minus
this affine polynomial times G supported only at indices 0,...,4.
It is zero by five-point Vandermonde and B_i≠0 there.

There is one more explicit rank-one correction a₂ b₂ᵀ. Its output
a₂ is the third divided difference on the last four sites divided by w;
its input b₂ is the fifth divided difference on the first six X clocks
divided by B. Hence b₂ kills B P4, including sigma. This correction
preserves all 14 reads and N sigma; it changes J3 by b₂ and H0 by
h₂ b₂ per unit coefficient. Use b₂ at index 5 (nonzero) to fit J3/G
to its line through indices 6,7. The same Vandermonde argument proves
on all nine sites that

    J3,H0 belong to span{G,yG}.

`two.py` sets the coefficient explicitly; it does not stop at proving
the compatibility of some unavailable tableau.

## Proof of all ordinary rooted conditions through grade 12

Let Z(z)=z_new−E(D z_old), with E evaluation at the nine new sites.
For an elementary vector Phi(tree) of size m≤7, all live stages, and
the three old copies, have the exact scalar profile (m/gamma)c^(m−1).
This is the physical Hermite cancellation: the original old compression
is exact to size 5 and on size 6 its only polynomial decoding error
is a multiple of sigma; N sigma=F supplies precisely its primitive.
The original 85 rooted-vector calculation and the whole size-7 band
scale homogeneously with s. Thus Z for size 7 is in B P3.
For sizes 8 and 9 the true residuals are contained respectively in

    R8 = B P4 + N(B P3),
    R9 = B P5 + span{1,x} N(B P3) + N(R8).

Indeed all children of size ≤6 give a pure product at the live sites
and old copies (hence the B factor); otherwise there is a unique child
of size ≥7. Integrating it contributes N Z and a polynomial of
degree ≤6 vanishing at the three copies, because their physical
rows integrate the decoder there. A remaining leaf contributes a
factor x and a polynomial correction still vanishing at the copies.
This gives the two stated inclusions.

With L_j(z)=sum b(1−c)^j z on the full physical output,
D_j(z)=L_j(Az)−L_(j+1)(z)/(j+1) equals
(NᵀWj−W_(j+1)/(j+1)) dot Z(z), by the same scalar integration by
parts, including the true origin. D_0,D_1 vanish on every vector.
D_2 is G, D_3 is J3 and D_4 is J4 in these coordinates.
Now G kills B P6 and so does yG on B P5. Both G and yG kill
N(B P3), because H0 and H1 kill B P3. Also H0 kills both B P4 and
N(B P3) since H0 is an affine multiple of G. Consequently G kills
R9, J3 kills R8, and J4 kills B P3. Accordingly D_j(Phi) vanishes
whenever m≥7 and m+j+1≤12; for smaller m it vanishes by direct
live purity of both Phi and A Phi and scalar quadrature.

To see sufficiency for *all trees*, induct on tree size m for the
weighted outputs L_j(Phi) with m+j≤12. If all children have size
≤6 the result is the pure-profile scalar moment. Otherwise only one
child can have size ≥7. The other children give a scalar monomial x^k;
expand this in y=1−x and replace each L_a(A Phi_child) by
L_(a+1)(Phi_child)/(a+1), just proved. The induction hypothesis and
ordinary integration by parts give the exact continuous value for each
term. In particular j=0 gives all rooted conditions through
grade 12; the exact total is 3,047 + 4,766 = **7,813**.

## Definite grade-13 failure and independent replay

`actual.py` reconstructs all 17×17 physical rows, b and c in balls
enclosing the above exact definitions. The first old diagonal is zero;
the second is s/8≠0 and all upper entries vanish identically. These
are ordinary lower triangular schemes, neither explicit nor SDIRK.
A complete rooted replay including all 12,486 grade-13 trees finds
6,905 definitely nonzero normalized top residuals for each scheme.
The first is the actual tree c⁵ A(c⁶), with normalized residual
91 b·[c⁵ A(c⁶)]−1 enclosed, respectively, near
−0.0000013209914285452 and −0.0015502799232914. That proves exact
order 12 by a strict interval sign. Intervals containing zero are
**not** counted as proofs that the corresponding tree passes.

For the one-parameter control at fixed t=1/3, `ball.py` and
`quadratic.py` enclose four old scales at which a 14×14 augmented
determinant changes sign and a 13×13 minor stays nonzero. The previous
rank bound makes the 14 linear equations consistent there. On their
two-dimensional affine solution spaces, the rank-one directions are
the a₂ b₂ᵀ above and a₁ b₁ᵀ, with b₁=(−sigma_1/sigma_0,1,0,...)
and a₁ supported at 1,...,8 killing W0,...,W4,G,yG. In
h₂ (NᵀJ3)−NᵀH0 = −NᵀE, changes are multiples of b₁ after restriction
to T: E is insensitive to both directions, and b₂ kills T. A nonzero
two-point minor against b₁|T in `scale.txt` excludes simultaneous
quadratic consistency for all four brackets. No claim of exhaustion
of the one-parameter scale line is made.

Replay with Python 3 + python-flint + SymPy alongside the fixed-scale
predecessor and its Boole source:

    python -B quadratic.py    # four one-parameter controls
    python -B two.py          # contraction certificates
    python -B actual.py       # tight boxes and entire rooted replay
