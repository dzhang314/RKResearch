# Complete moving pair-zero exclusion in the standard free-sigma F13 attachment

This closes the remaining **singular moving old-site branch**
of the distinct-live F13 attachment in the actual free-\(\sigma\)
F9, F11, F13 construction. The proof is arithmetic in
characteristic zero and at two small exact residue places.
It does not rely on finding no numerical root, on
restricting coefficients to rational numbers, or on
assuming the actual opening parameter has finite reduction.

The old pair-zero and Lobatto constraints are from the
[many-contact reduction](../erk12-f13-real-many-contacts-lobatto-support),
with the [Newton dispatch](../erk12-f13-real-all-contact-newton-dispatch)
for zero offsite nonterminal labels. The two fixed old-set
cases are proved separately
[here](../erk12-f13-lobatto-all-contact-singleton-fixed-veto)
and
[here](../erk12-f13-lobatto-offsite-singleton-old-unit-veto).
Here the unique offsite nonterminal \(a\) and the
unit-clock terminal are both offsite. All six raw
clocks are distinct and have live individual weights.
Both of the surplus non-Jacobi old sites \(p,q\) may
move, have either sign, or be exterior.

We impose the **actual** standard older construction:
three early F9 evaluations at \(0,\rho,\eta\) after
dilation with \(\rho\ne0\), followed by literal new
\(x,y\) evaluations and then \(h,e\). Use the original
free-\(\sigma\) F9 two-dimensional size-six source and
its two actual cardinal corrections forming \(D_{11}\).
In particular \(D_{11}\) has degree at most five and
its five arbitrary-column evaluations are literal;
\(D_{13}\) has degree at most six and seven literal
evaluations. The two lower pair-zero rows are genuine
arbitrary-column primitives of \(D_{11}\), as in the
[actual F11–F13 assembly](../erk12-f13-seventh-eval-delayed-safe).
The original normalized opening guard is
\(\Theta\ne0,2\), with \(v_0\ne0,2\) in its
two-point functional. No claim is made for a different
degree-six decoder with no such F9/F11 structure,
or repeated or ordinary-dead raws.

## 1. Two original scalar conditions and their complete census

Let \(h,e,u,v,a\) run through all ordered assignments of
the five distinct positive Jacobi roots. The sites \(u,v\)
are the two old lower pair-zero rows, in physical
chronological order. The two other old lower sites
are \(p,q\), not Jacobi roots and not \(0,1\).

The exact \(e\) column of \(D_{13}\) forces
\[
 I_e K_6=0,\quad K_6=X(X-h)(X-u)(X-v)(X-p)(X-q).
\]
In \(D_{11}\) the column for \(v\) is an exact
\(K_4/K_4(v)+k(X-v)K_4\), with
\(K_4=X(X-u)(X-p)(X-q)\).
Its primitive must vanish at both \(u,v\) by
actual chronology. Thus the determinant of
\((I_tK_4,I_t(XK_4))\) for \(t=u,v\) vanishes,
without dividing by any individual primitive.

Writing \(S=p+q,P=pq\), \(K_b=X(X-h)(X-u)(X-v)\)
and \(M_i=I_e(X^iK_b)\), the first equation gives
\[
 P=(SM_1-M_2)/M_0.
\]
All \(M_0\) are nonzero. Both rows of the actual
determinant become affine in \(S\). The real outward
replay checks its leading degree and strictly positive
discriminant at all 120 ordered Jacobi assignments.
At each of the two resulting \(S\) roots it also checks
the strictly positive discriminant \(S^2-4P\) and
exact separation from all forbidden clocks.
Thus there are 240 guarded unordered physical pairs
counted over these assignments. These are only roots
of the two scalar gates; no pair is treated as a
tableau candidate or assumed to pass the third gate.

## 2. Earn the original earlier source constraint

Let
\[
 K_3=X(X-\rho)(X-\eta),\qquad
 {\cal H}=K_3\mathcal P_2\cap\ker\Lambda .
\]
This is the two-dimensional actual size-six source
before the added \(x,y\) evaluation rows, not an
inferred rough-vector dimension. Its real primitive
space consists of polynomials \(I_X f\) for
\(f\in{\cal H}\), of degree at most six, with a
double zero at zero and with derivatives zero at
\(\rho,\eta\).

At most one of the three pre-\(y\) physical
sites \(\rho,\eta,x\) can be a lower pair-zero:
such a row's \(I_s\) vanishes on both actual
basis polynomials of \({\cal H}\).
If two are \(\rho,\eta\), their primitives
would have double zeros at all of \(0,\rho,\eta\),
giving dimension at most one. If two are
\(\rho,x\), factor \(X^2(X-\rho)^2(X-x)\);
the remaining degree-at-most-one multiplier has
one nontrivial derivative constraint at \(\eta\)
since the factored polynomial is nonzero there.
This again gives dimension at most one.
The \(\eta,x\) case exchanges the early roles.
These arguments include real exterior and
signed clocks as long as the physical evaluations
remain distinct. Consequently the later pair-zero
site \(v\) is the actual \(y\) row, and
\((\rho,\eta,x)\) is one of the six chronological
orders of \((u,p,q)\).

For the earlier zero \(u\), the \(y\)-tap has not
arrived, and the literal lower primitive condition
requires \(I_u\) to vanish on the whole \({\cal H}\).
In dimension three this means that its three
original moments
\[
 m_j=I_u(K_3X^j),\qquad j=0,1,2
\]
are proportional to \(\Lambda(K_3X^j)\).
The \(m_j\) are not identically zero:
testing the linear combination with
\((X-\rho)(X-\eta)\) gives the positive integral
\(\int_0^u X(X-\rho)^2(X-\eta)^2\,dX\).
The original functional after dilation uses nodes
\(\rho a_0,\rho b_0\), where
\[
 A=12\Theta^2-45\Theta+40,\quad H=15(\Theta-2)^2,\quad
 a_0=A/H,\quad b_0=2/\Theta,\quad v_0=\Theta A/H,\quad
 \omega=v_0^3(3v_0^2-15v_0+20)/16,
\]
and \(\Lambda(g)=g(\rho a_0)-\omega g(\rho b_0)\).

## 3. Clear the actual three moments and transfer every place

Set \(E=\Theta A-2H\),
\(D=3\Theta^2-15\Theta+20\), and
\(W=3\Theta^2A^2-15\Theta A H+20H^2\).
After clearing the same denominator \(16\Theta^2H^5\),
the three literal \(\Lambda\)-moments are
\[
\begin{split}
 \mathcal L_j={}&16\Theta^2H^{2-j}
 (\rho A)^{j+1}(\rho A-\rho H)(\rho A-\eta H)\\
 &-\Theta^{2-j} A^3W(2\rho)^{j+1}
                    (2\rho-\rho\Theta)(2\rho-\eta\Theta).
\end{split}
\]
Exactly \(A E D\) may be cleared from all three.
The factor \(A\) is visible in both summands.
Modulo \(E\), \(v_0=2,a_0=b_0,\omega=1\);
\(\Theta H\) is invertible in that quotient.
Also \(A-H=-D\) and
\(W=12D^2(4\Theta^2-15\Theta+15)\).
The three factors are pairwise relatively prime.
The symbolic replay checks the original rational
identities and exact division with the physical
variables \(\rho,\eta\) kept symbolic.
The first two factors cannot vanish under
\(v_0\ne0,2\). The last has discriminant \(-15\)
and cannot vanish for real \(\Theta\).
Write \(\widetilde{\mathcal L}_j=\mathcal L_j/(AED)\).
The degrees are bounded by \(9,8,7\).
Hence all three actual proportionality minors
\(m_j\widetilde{\mathcal L}_k-m_k\widetilde{\mathcal L}_j\)
must be zero simultaneously, with degree bounds
\(9,9,8\) respectively. This is the third gate
checked below, not an imposed theoretical ratio.

At prime \(100003\) the five Jacobi roots are
simple and completely split over the prime field.
The replay uses the specified irreducible quartic
residue extension and checks every permutation
of these five residues. The \(M_0\) denominator
and then the symmetric quadratic leading
coefficient are units in all the residue cases.
Consequently an actual \(S\) is integral at
any place above this prime, and the actual
\(p,q\) are integral by their monic quadratic.
Any reduction lies in the two successive quadratic
extensions of the split-root residue field, so
is represented in the encoded fourth-degree
extension. Both quadratics have two simple
roots and all required original clock guards
are units in all reductions. The check covers
\(120\cdot 2\cdot 6=1{,}440\) earlier orders.

The cleared minors have integral coefficients
at that place: the polynomial division above
only requires powers of the fixed leading
coefficient of \(AED\), a prime unit,
and the integrals have small integer
denominators, also prime units. At least one
minor always has a unit coefficient at its
characteristic-zero degree bound. This
proves the true opening parameter \(\Theta\),
if any, is itself algebraic and integral
at the place: normalize that minor to
monic and apply its defining equation.
Equivalently, no simultaneous projective
root at infinity was overlooked. Its
residue must therefore be a common root
of all three reductions. But the exact gcd
is one in each of the 1,440 fields/orders.
The same independent-place test at \(100019\)
gives the same complete result. A single
successful place already proves the stated
characteristic-zero real exclusion.

Combined with the fixed cases and the earlier
contact and offsite theorems, this closes the
actual standard free-\(\sigma\) F13/six-distinct-live-raw
architecture under the reported dense and safe
span hypotheses. It does not close nonstandard
old heads, multiple raw copies at the same clock,
ordinary-dead raw rows, or the unrestricted
nineteen-stage ERK12 problem.

## Replays

Python 3, SymPy and python-flint.

    set -o pipefail
    sha256sum -c MANIFEST.sha256
    python3 -B symbolic.py | cmp - symbolic.log
    python3 -B scalar.py | cmp - scalar.log
    python3 -B places.py | cmp - places.log
