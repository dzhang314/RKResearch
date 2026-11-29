# Exact ten-row low flag: all seven real ghost rows

This extends the six physical rows of [the signed-origin live flag](README.md).
It constructs all seven ghosts, with different numerical clocks and
nonzero amplitudes, alongside the zero origin, one dirty row and the
first nonorigin weighted row. The seven later weighted rows and all
higher causal actions remain unconstructed. In particular, this is
not an order-13 existence result or a new width bound.

We use normalized clocks, so that the weighted anchor is at 1.
Write h_g for its prescribed amplitude on ghost g, zero on the origin,
dirty and weighted anchor. Fix the first three ghost rows from
replay.py. They define a constant E4/h, an affine E5/h and a quadratic
E6/h, and similarly an affine R=Ah/h and a quadratic S=A(ch)/h.
The anchor's two genuine errors at grade six still select their
separate coefficients of U from the first packet. Every added ghost
will fit these five shapes. Its dirty tap remains βh.

## Fourth ghost: a squared quadratic, not a near vanishing determinant

Denote the first two ghost clocks by u,v and the third by t=−1/2.
For a fourth clock z use k=1/h_z and normalized taps a_j at the
five nonzero, nondirty sites (u,v,1,t,z). Their moments m=1,…,5 are

    sum a_j x_j^m = M0_m(z) + k M1_m(z),
    M1_m(z) = z^(m+1)/(m+1),

where M0_m is −βd^m plus the birth shape at m=3,4,5. They determine
the five taps uniquely by Lagrange interpolation after weighting them
by x_j. For each old site j, the cardinal polynomial for this
recovery is its four-static-site cardinal multiplied by
(X−z)/(x_j−z). In the read A(ch)/h−z Ah/h, the factor x_j−z cancels;
the new site contributes zero, and the weighted anchor has h=0.
Therefore this read is exactly affine in k, with equation
p(z) k+q(z)=0. These two polynomials are computed without elimination
in extension.py.

The other read Ah/h=R requires the additional moving-site term
a_z/k. Multiplication by k z∏_(x_j static)(z−x_j) clears its
denominators. Substituting k=−q/p gives a polynomial of degree 14;
the code verifies its exact factorization

    constant · z^4 (z−u)^2 (z−v)^2 (z−t)^2
             · [ z² + (−2529+179√31) z/1640
                    + (778−203√31)/1640 ]².

The inner quadratic has opposite signs at
11252537559878/10^13 and 11252537559879/10^13, and its derivative
has strict sign on this interval. The exact rational interval replay
checks these signs, the coprime guards, and the nonzero evaluated
p and q. Choose this unique real root z4. This is not an acceptance
of an almost-zero residual: the squared factor gives equality at
the stated algebraic root. Set h4=−p(z4)/q(z4).

## Fifth ghost: a genuine quadratic amplitude

Use z5=5/4. On the five old nondirty, nonzero sites solve the same
five moments with the self tap zero. This gives a0 + k a1.
The one remaining variation has self tap λ and old taps λ n,
where n is the unique vector with moments −z5^m,
m=1,…,5. The read S−z5 R determines λ=l0+l1k since its
coefficient is the nonzero sum of (x_j−z5) h_j n_j. The other
read, multiplied by k, is the quadratic

    f2 k² + f1 k + f0 = 0,
    f2 = sum h_j(a1_j+l1 n_j),
    f1 = sum h_j(a0_j+l0 n_j)+l1−R(z5),
    f0 = l0.

Take k=(−f1+√(f1²−4 f2 f0))/(2 f2). The exact interval ledger
proves the action pivot lies in (−3,−1), f2∈(−1,−0.7), the
discriminant lies in (2,3), and the selected k∈(−2.1,−2).
The equalities are algebraic consequences of these formulas;
intervals certify only strict guards. Set h5=1/k.

## Last two ghosts: ordinary Vandermonde solves

The five existing distinct ghost clocks and amplitudes now fix
a quartic H. Its exact guards include H(0)∈(5,5.5) and
H(1)∈(−1,−0.9). Use z6=−3/4 and z7=7/4 with h=H(z);
both are nonzero. For each new row, write m_j for its five
prescribed normalized moments after removing the dirty tap. The
weighted anchor is the unique non-ghost source among the nonzero,
nondirty sites. Since XH has no constant coefficient, its moment
computed from the five m_j gives

    a_anchor = (moment[XH]−S(z))/H(1).

Subtract this tap from m_j to obtain the ghost moments m'_j. Given
Ah/h=R(z) and H(0)≠0, the ghost zeroth moment is then fixed by

    m'_0 = [R(z)−sum_(j=1)^4 H_j m'_j]/H(0).

This is an ordinary six-site Vandermonde solve for the sixth
ghost. For the seventh use those same six prior ghost sites and a
zero self tap. The origin tap fixes the full physical row sum in
each case. All stages obey strict chronology, with the weighted
anchor between the second and third ghosts.

Normalize back with a=r_4 in (0.42,0.43), as in the first packet.
The interval replay verifies that every dirty and ghost clock is
different from any weighted clock, as well as from every other
clock (apart from the prescribed identifications of origin and
anchor with their own slots in the weighted rule). It additionally
recomputes all low births and low transfers on the actual triangular
rows as an independent enclosure check. This last check is not the
proof of equality.

Run `python3 -B extension.py` with SymPy. It imports the first packet's
exact prefix; all interval operations are outward rounded rational
arithmetic with explicit square-root bounds. The seven weighted
completion rows, grade-seven onward action, and actual rooted
order remain separate obligations.
