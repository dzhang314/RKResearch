# Fourth gain: closing the first-deficient interval via level two

**Written theorem, independently audited; not Lean-certified.** For a
lower triangular tableau of word order \(p\), over a field with
\(p!\ne0\), either word filtration gains at least four dimensions
from \(F_j\) to \(F_{j+1}\) when \(p\ge64\) and \(32\le j\le p-32\).
Use the [supported two-slack argument](DIRK-SUPPORTED-TWO-SLACK.md)
at \(g=3,m=32,N=33\). It leaves only the first central plateau
with internal split \((2,2)\), which is excluded below.
The key is to use the **preceding** saturated plateau, and quotient
out its one possible primitive-invisible error. No assumptions on
nonzero diagonals or clock multiplicities are added.

## 1. A rectangular count

Let m ordinary physical samples p₁,…,pₘ **span** q physical rows,
q < m, with diagonal X, triangular B, error space W of dimension w,
and the usual relations
\[
 p_1\in\operatorname{im}X+W,\qquad p_{a+1}-Xp_a\in W,\qquad
 (a+1)Bp_a-Xp_a\in W
\]
(the last includes a = m). For invertible m!, we claim
\[
                       q\le 2w^2+5w .
\]
In particular at w ≤ 2 we have q ≤ 18.

Choose an isolated virtual row with clock zero and h₀ = (1,v)
such that p₁−Xv ∈ W; take hᵢ = (0,pᵢ/i!) for i ≥ 1.
Extend B by a first column so Bh₀ = h₁, and W by zero.
Embed the q+1 coordinate rows as independent profiles
(λh₀,…,λhₘ) in the ambient row space of length m+1.
Use the ambient right shift T, inserting zero in the first entry.
The two identities (A) of [the anchored count](ANCHORED-CHRONOLOGICAL-RANK.md) hold
unchanged by comparing the m+1 values:
μBT = μ on R, and (λX)T = (λT)X−λ on E, where λT belongs
to the embedded row space because λ ∈ C = RB. In particular
Lₐ is defined by requiring the ambient shift of a prefix row to
lie in that same prefix. The flag proof uses no other shift images
except those required to be coordinate rows by the definition of L
or the displayed identities. Thus (B), (C), (D) and the level count
apply unchanged.

At the last cut Q = q+1 the whole embedded row space cannot be
shift invariant: it contains (1,0,…,0), cyclic for the ambient shift,
and Q < m+1. Therefore dim L_Q ≤ Q−1. Since C ⊂ L_Q and
dim E ≥ Q−(2w+1), this gives f_Q ≤ 2w. The last level 2w+1 of
the anchored count is missed, forfeiting its entry. Consequently
q−w = κ_Q ≤ 2w + 2∑_{i=1}^{2w} min(i,w,2w+1−i)
= 2w² + 4w, as claimed.

## 2. The terminal transfer and its expansion

The ledger spends both slack units at level 3. The level-4 start
has κ=14 and s−dₐ=3, so dₐ−κₐ≤1 and the primitive reads all
three errors there. Thus it occurs at physical prefix 17, and
its full block J consists of rows 18:23. As in the [higher-gain argument](DIRK-HIGHER-GAIN.md)
write P for a full annihilator of W on this 23-row prefix,
T=PX, D=PB; subscripts indicate shorter prefixes. The final
ker D is the supported column kernel of B_J. Its zero-clock part
H=ker D∩ker T has h≤1, since at most three zero clocks exist
and J has even fibers. D₁₇|W₁₇ injective also ensures P is
injective on the generic pencil kernel and at infinity.

There is a nonzero rational transfer with full column rank r,
\[
      P R(n+1)G(n)=T R(n)=n D R(n),
\]
normalized so R through 17 is regular and full rank at infinity.
Indeed use t=3−h shifts with first state modulo H. The usual square
determinant has degree ≤23+3t−6+h after endpoint losses, below
32−t. Every actual start gives a nonzero solution: if its projected
chain vanished, the columns would all vanish through row 17, so
the clock and primitive advances would be exact on these columns.
The last two start at the same proper clock and demand distinct
primitive ratios. Thus the decreasing initial-state flag stabilizes
with dimension h+r>h by step t−1. The generic no-predecessor
claim follows by specialization at infinity: T ker D has rank
3−h, equal to the generic rank on the pencil kernel, and meets
PH trivially since both kernel vectors vanish through 17 and a
clock image has no zero-fiber part. This gives the invertible
transfer on the moving complement, as in the supported proof.
The last projection of the generic t-chain kernel is exactly the
moving complement (shifted by t), since a stable start has a unique
continuation and every transition on this complement is invertible.

Every nonzero constant row combination of R has growth degree at
least −31. Indeed the chain has generic nullity r, and a maximal
minor containing all constant shift rows uses at most
23+3t−h−r ≤ 31 primitive rows. Maximal minors give Plücker
coordinates for its kernel, hence by projection for the last-state
plane. Choose a row minor of maximal growth through 17 as
normalizing identity. All entries and constant linear combinations
are ratios with this common denominator of degree at most 31.

Write G=G₀+G₁/n+O(n⁻²). It is regular since P₁₇ is injective
on ker D₁₇. The full J forces
\(R_J=n²U+nV+O(1)\) with U of rank r on proper rows. Indeed
the block pencil of the [higher-gain argument](DIRK-HIGHER-GAIN.md), multiplied by B_J,
has degree-one right side with leading rank r by injectivity
modulo im B_J. The original equation gives degree two and leading
rank r on proper rows, also using clock preservation. The clock
transfer on these rows makes G₀ similar to the restriction of the
proper clocks to this leading plane, hence invertible and
diagonalizable. The zero rows stay regular by their shift equation
since the error is read through 17. Write C=X_J, N=B_J. Then
\[
 NU=0,\quad NV=CU,\quad UG_0=CU,\quad
 U(G_1+2G_0)+VG_0-CV=0.
\]
For each eigenspace E_ξ of G₀, the last equation on the ξ-fiber
gives \((G_1)_{\xi\xi}=-2\xi I\). If
\(E=R(n+1)G(n)-XR(n)\in W\), then its constant term E₀ cannot
vanish on any nonzero eigenvector z∈E_ξ: on the physical ξ-fiber,
\[
             (N E_{0,J})z=-\xi NVz\ne0 .
\]
To see this multiply the shift expansion by N and use NU=0.
The constant terms from the regular part of NR_J cancel on
matching labels; the remainder there is NV(G₀+G₁)z.

We repeatedly use a consequence. If a nonzero constant row
combination f of R with growth degree d≤0 satisfies
\(f(n+1)G(n)-x f(n)=O(n^{d-2})\), it is impossible. Its leading
row l has lG₀=xl, so x≠0. At the next order restricting to E_x
gives (d−2)xl=0. But −31≤d≤0 and char 0 or >64.

## 3. Quotient the earlier saturated block

Level 2 has κ from 4 to 8 and split (2,2). Let A and C now
denote the physical prefixes at its start and end, K=C\A.
The count dim(S∩E)=dₐ≤κₐ gives Lₐ⊂C_flag and likewise
L_c⊂C_flag. Thus their physical restrictions are the row
spaces of D_A and D_C, and D reads precisely two dimensions
on W at both cuts. Write u=dim W_A, v=dim W_C, so
\[
           2\le u\le v\le3,\quad |A|=4+u,\quad |C|=8+v.
\]
Here C_flag denotes the row space RB of the anchored argument,
not the physical prefix C.

If v=3 let w∈W span the kernel of the map W→D_C W_C; in
particular Bw∈W through C. If u=3, w is nonzero on A;
if u=2, it vanishes there because D_A reads both visible errors.
When v=2 no quotient is required, and w is omitted.

For u=v the physical block K has length four, hence is a full
square-zero block, rank two, commuting with its clock. Consider
the case u=2, v=3, length five. We claim that quotienting K
by w_K restores those same properties. In the notation of the
anchored fiber proof, \(U|_K=V|_K\) has dimension two, is
clock invariant, and belongs to the left kernel of B_K.
It annihilates w_K since the physical L_c rows are D_C rows
and w vanishes earlier. Each clock-supported basis row λ_K of
this space has a same-clock preimage μ_K under right
multiplication by B_K, also annihilating w_K. Indeed choose
λ∈L_c∩E with the required restriction. Then μ=λT_flag∈R_flag
annihilates W. Its off-clock K component belongs to V|_K by
the anchored fiber argument, so dropping it preserves both
the image and annihilation of w_K.

The two rows and their two preimages are independent, by
multiplying by B_K. Thus they span the four-dimensional
annihilator of w_K and give a clock-homogeneous basis in
which right multiplication is two length-two arrows. In
particular X_K and B_K descend to the quotient by w_K, with
the asserted rank, square-zero and commutation properties.

If u=v=3 we need one correction for X. The three-dimensional
ker D_C projects onto just the line of w_A: it contains the
two independent supported directions of ker B_K as well as w_C.
Thus the leading restriction of R to A lies in this line.
It cannot vanish on any nonzero eigenvector of G₀, by E₀≠0
there and visibility through A. The leading shift on such an
eigenvector therefore gives X_A w_A∈W_A. Let x∈W lift it to C
and write δ=X_C w_C−x_C, supported on K. In fact B_K δ_K=0.
For λ∈L_c∩E the anchored commutator gives λX∈L_c; all its
physical rows annihilate w_C. Hence λδ=0. These restrictions
λ|_K span the row image of B_K by the constant-plateau
decomposition L_c=Lₐ+(L_c∩E) and full-block equality.

In either v=3 case eliminate w on its first nonzero pivot row
and delete that row. For v=2 do nothing. The resulting head
has length 6 with two visible errors and the resulting block
has length 4. Write primes for this projection, using zero
insertion before applying the matrices. B' is triangular,
X' is diagonal. On the block N=B'_K is square zero with
image equal to kernel, and commutes with X'_K. The actual
samples on this shorter prefix still span, but **we do not
need their clock equations** in the correction case.
The primitive maps B' on both prefixes are well defined
modulo W' since Bw belongs to W there. More explicitly
P'B' after projection identifies with PB up to invertible
row operations, as P' composed with projection annihilates
exactly W at each cut. Therefore the head primitive kernel
has dimension two, and the end primitive kernel consists
of the two supported kernel directions of N. The two
visible errors on the head are detected by the primitive.

Write Y for the projection of R. The equations have become
\[
 Y(n+1)G-nB'Y\in W',\qquad
 Y(n+1)G-X'Y-\delta l\in W',
\]
where δ is zero except possibly for u=v=3, and in that case
l is the rational row removed as coefficient of w. It has
nonzero constant term by the leading restriction proved above.

## 4. The correction cannot supply a leading shift

Use H for the shortened head. Let F lift errors on H to K
and put \(A_* = B'[K,H]-F B'_H\). On the head primitive
kernel, A_* is injective modulo im N: otherwise a nonzero
head kernel vector would extend to the end primitive kernel,
which is supported on K.

If Y_H is nonzero, let a≤0 be its growth degree. Its leading
matrix is columnwise in the head primitive kernel. The exact
block equations, writing a plus for shift, are
\[
 Y_{K,+}G = nN Y_K+ n A_*Y_H+ F Y_{H,+}G,\qquad
 Y_{K,+}G-X'_K Y_K=F(Y_{H,+}G-X'_H Y_H)+\delta_K l .
\]
Multiplying the first by N proves that NY_K has degree a+1
with nonzero leading matrix L, since \(N A_*\) is injective
on the earlier leading columns and G₀ invertible. The same
equation then gives degree a+2 for Y_K with leading matrix Z
satisfying \(ZG_0=L\). Multiplying the second equation by N,
using \(N\delta_K=0\) and clock commutation, gives
\(LG_0=X'_K L\). Hence \(ZG_0=X'_K Z\).
The entire left side of the second equation has degree at most
a+1≤−1, since Y_K is regular. It follows that δ=0:
in the only correction case l has nonzero constant term.

Now a row of Y_K attaining a+2 has clock error of degree at
most a, contrary to the two-coefficient consequence of §2.
Thus Y_H=0. The first block equation and N²=0 then give Y_K=0
as well. In summary R through C is either zero (v=2) or a
multiple of the lost error w_C (v=3).

## 5. A single line of profiles cannot fill the bank

We now have a prefix F⊂{1,…,17} seeing all three errors with
\[
        R_F=w_F s(n),\qquad X_F w_F,\ B_F w_F\in W_F .
\]
For v=3 take F=C. The clock condition follows from §3 and
δ=0, or directly from the shift on this line. If v=2 extend
C to the first prefix where all three errors are visible,
and take w spanning the prior invisible error line. Until its
last row the transfer remains zero: both errors vanish there
and a first nonzero exact row conflicts with the two equations.
On this new row w is supported on its last axis, giving the
assertions. In either case s≠0, since otherwise the errors
would vanish everywhere and no first nonzero row could exist.

Extend w to the full prefix of 23. Let x,b∈W be the unique
lifts of X_F w_F,B_F w_F. Put δ=Xw−x, γ=Bw−b and
Z=R−w s. Reading the two errors on F yields
\[
          Z_+G=XZ+\delta s=nBZ+n\gamma s .
\]
There is a first nonzero row z of Z since P is injective
on the generic pencil kernel. With y,c its clock and diagonal,
α,β its entries of γ,δ, it satisfies
\[
        (y−nc)z=(n\alpha−\beta)s,\qquad
        z_+G=yz+\beta s .
\]
If y=c=0 then α=β=0, impossible. Otherwise K=yα−cβ is
nonzero, since K=0 gives z_+G=0 as well. Write
\(s=S f,\ S=y−nc,\ z=(n\alpha−\beta)f\) for a rational row f.
Then \(f_+G=g(n)f\), with \(g=nK/((n+1)\alpha−\beta)\).
Invertibility of G₀ forces α≠0 by comparing growth, so
\(g=\tau n/(n+d)\) with τ≠0.

Every row of Z is a polynomial multiple of f. Indeed if earlier
multipliers have degree at most j≥1, a later row of clock y,
diagonal c and correction β has primitive formula
\[
 (y−nc)Z_i=(nQ−\beta S)f,\qquad \deg Q\le j .
\]
For y−nc nonzero its rational multiplier L satisfies
\[
       \tau n L(n+1)=(n+d)(yL(n)+\beta S(n)).
\]
If c≠0, substitute L=(nQ−βS)/(y−nc), cancel n, clear
both denominators and evaluate at n=y/c−1. This forces
the numerator of L to vanish at y/c. If y=c=0 the primitive
requires βS(0)=0, and the shift gives directly the polynomial
multiplier \(L(n)=\beta S(n−1)(n−1+d)/(\tau(n−1))\).
Thus the maximum degree increases by at most one per row.
A new degree D≥3 forces y=τ and d=D by the top two shift
coefficients. Degrees 3 and 4 cannot both occur. All rows
of R are polynomial multiples of f of degree at most three.

Let r be that polynomial column and V its coefficient span,
dim V≤4. The transfer and pencil give TV=PV=DV by testing
row annihilators of the polynomial identities. Hence
XV,BV⊂V+W. Also V∩W≠0: otherwise the span of the row
polynomials of Dr has dimension dim V, and is therefore
the whole span of the coordinates of r. Its n-multiple,
read from Tr, would still lie there, impossible for a
nonzero finite polynomial space.

Causally quotient the 23 rows by V: interpolate on its
earliest independent pivot rows, subtract that interpolant
and delete the pivots. The induced X (zero insertion,
application and projection) is diagonal and B lower triangular;
the discarded V terms contribute only to the projected W.
For the initial clock-image condition use the same decomposition
of a preimage of p₁ modulo W. All 32 projected samples still
span at least 23−4=19 rows with at most two errors, contradicting
§1. This excludes the first-deficient allocation.

## Stage count

The new fourth threshold is \(d_4=33\), replacing 34. With
\(d_1=3,d_2=6,d_3=18\) and \(d_k=2k^2+k-2\) for \(k\ge5\), use
the [balanced count](DIRK-LINEAR-WORD-BOUND.md#count-the-same-residual-layers-from-both-ends).
The fourth layer adds one stage at order 66 and two from order 67
onward. For example:

| Order | Previous floor | New floor |
| ---: | ---: | ---: |
| 66 | 181 | 182 |
| 67 | 185 | 187 |
| 70 | 198 | 200 |
| 128 | 482 | 484 |
| 256 | 1,342 | 1,344 |

The [arithmetic replay](dirk-higher-rank-count.py) checks these
numbers and the exact increments. Over a nonzero commutative unital
ring, the cleared tall condition makes \(p!\) a unit, so reduction
modulo a maximal ideal gives the same bound for the unchanged stage
count. No ordered-field assumptions are used. Orders 1–20 and the
Lean-certified floor are unchanged.
