# Reducibility is necessary for a rational weighted literal-origin hull

In the normalized real width-twenty DIRK14 seven-pair chart of ranks
\((e_6,e_7,e_{11},e_{12})=(12,15,19,20)\), suppose there are eight
ordinary weights and the literal first class is weighted. Write the
seven proper weighted nodes as the roots of \(W_\theta=J_7+\theta J_6\)
as in the [one-parameter chronology](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-parametric-chronology/README.md).

**Result.** For rational \(\theta\), the polynomial \(W_\theta\) must be
reducible over \(\mathbb Q\). In fact the projective residue of
\([1:\theta]\) at \(17\) must be one of \(6,-1,\infty\). No assumptions
are imposed on the real signs, sizes, or rationality of tableau
entries, and the terminal clock is not prescribed. These are
necessary restrictions in this specific rank-five mask chart, not
an unrestricted stage bound.

## 1. Every admissible tuple at seventeen

We use the [finite-spectrum equations](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-finite-parameter-spectrum/README.md)
on the actual first five distinct proper debuts. At most one of the
first three heads can vanish. The two actual scalar-band columns
\(\mathcal JP,\mathcal J(xP)\) and the fixed \(v_r=rJ_6(r)\)
are as in the [projective seventeen proof](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-projective-seventeen/README.md).
In the boundary chart use its exact normalized second column and
\(v_r=rJ_7(r)\). This change is made before reduction, so the
actual scalar equations continue to hold. We use the same early-dead
cubic, and the same all-live pole and singular checks, at every
selected tuple. They earn \(L=1\) by scaling by a valuation unit
in the regular all-live case.

The new replay verifies **all** usable ordered roles at each
\(t\in\{0,1,\ldots,15\}\) and at infinity, with the strengthened fifth
test in §2. The reductions at these places are square-free. In
the affine case \(t=6\) there is one zero root and the other six
are nonzero; at infinity there are six nonzero finite roots and
one projective root at infinity. At the other tested affine places
all seven role roots are finite, nonzero and distinct, and all
selected \(v\)-values are nonzero in every test. All proper-root
differences and the additional interpolation-node differences from
zero are units for the selected roles. Thus these computations
apply at any extension of the base valuation when the actual five
roles avoid the indicated exceptional root, not just at a place
chosen using a high-transitivity assumption.

We count ordered \(d,e\) in both cases. In the early-dead case
the dead role is distinguished; the two live roles can be named
in either order before normalizing one to \(1\).
In the all-live case, permuting the first three labels merely
reorders the simultaneous Hermite conditions and the names of
the three unknown heads. The affine \(L=1\) plane is unchanged.
With these symmetries the counts for seven usable roots are
\(7\cdot 6\cdot5\cdot4\cdot3/2=1260\) early-dead roles and
\(\binom73\cdot4\cdot3=420\) all-live roles.
The counts for six usable roots are \(360,120\), respectively.
Checking one tuple per orbit of the residue-field Frobenius
suffices: the polynomial identities, bounds on degrees and
existence of a common root are equivariant under this field
automorphism. The check enumerates every orbit and verifies these
total role counts. No choice of Galois group of a real hull is
used for this census.

## 2. One true completed pair, masked or unmasked

Retain the notation for the regular five-head plane in the
finite-spectrum proof. In particular \(\chi(d)=1\),
\(F=\phi(d)\), \(\Xi=\phi-F\chi\),
\(\widetilde p=p_0-Y\chi\), and \(W(x)=1-F(x-d)\).
There is no completion before the fourth proper debut, and
any completion before the fifth is at a zero \(\sigma\) of
the affine multiplier \(W\). Thus there is only one completion
before the fifth, and \(F\sigma=dF+1\). Let \(m\) be its later
stage row, \(m_0\) its earlier row, and
\[
                 \Delta h\coloneqq h_m-h_{m_0}\ne0 .
\tag{1}
\]
On a masked class use its projected head on the later raw, which
is already this difference.

The full completion equations of the finite-spectrum proof also
hold for an unmasked pair. To see this, first use the actual
compensated \(\widetilde p(\mathbf c)+\mathbf h\). At \(m_0\) its \(A\)-output is
zero. At \(m\) its \(A\)-output is its diagonal \(\delta_m\)
times \(\Delta h\): every earlier input is zero and no other
pair has completed. The grade-seven negative discrepancy has
multiplier \(-Y(x-d)\) on \(\mathbf h\).
At the two same-clock unmasked rows the scalar primitive agrees,
so subtracting the two actual equations gives
\(\delta_m=Y(\sigma-d)=Y/F\). In the masked projection this is
the same comparison with the earlier raw already removed. The
division by \(F\) is an exact characteristic-zero identity;
the resulting polynomial tests will be cleared before reduction.

For \(k=0,1\) use next the true compensated full mark
\(C^k(p_h(\mathbf c)+\mathbf h)\), where \(p_h\) interpolates zero at the origin
and \(-h\) at the first five proper debuts. At \(m_0\) its output
is zero; at \(m\) the output is
\(\sigma^k\delta_m\Delta h\). The grade-eight pure trace lies in
\(\mathbf h\mathcal P_2(C)+\mathbb R\mathbf v\). At an unmasked pair at \(\sigma\)
the scalar primitives and the two \(v\)-values agree, so subtracting
the raw equations cancels both and gives quadratic head multiplier
value \(-\sigma^k\delta_m\). At a masked pair the same cancellation
is built into the projection. Thus in both cases one may append
\[
                   (1,\sigma,\sigma^2,0,-\sigma^k\delta_m)
\tag{2}
\]
to the four proper rows in the same determinant. Multiply (2)
by \(F^2\) and use \(F\sigma=dF+1\) and \(F\delta_m=Y\).
This is precisely the old cleared diagonal condition, now
established on either actual pair type.

The other equations have the same extension. The scalar \(P\)
has zero compensated input through the fifth and repeats at
\(\sigma\); its quadratic head multiplier vanishes there by
the same subtraction, giving the scalar rank minors. The full
mark multiplied by \(C-\sigma I\) is zero through the fifth,
including through the actual pair, so \(D_1-\sigma D_0=0\).
Lastly let \(\tau\) be the true fifth-row tap into \(m\) times
\(\Delta h\). The scalar \(\Xi\) has zero strict-prefix inputs,
even at the completed pair, because its scalar value is zero
at every earlier unmasked label and cleared on masked classes.
The grade-six marked input has only this one extra tap. Its
fifth diagonal elimination gives \(\Xi(e)\tau=-C_e(\eta)\).
The grade-seven first full mark has the same \(\tau\) as its extra
output, giving \(D_0-\Lambda\tau=0\) with the same cofactor
\(\Lambda\). This proves the common feedback equation with no
nonvanishing cofactor assumption. None of these arguments treats
a pooled matrix as triangular.

Finally, each cleared equation in the fifth head \(\eta\) can
be combined with **either** actual scalar linear equation
\(T_j\eta+B_j=0\), \(j=0,1\). For example,
\[
 u_0+u_1\eta+u_2\eta^2=0
 \quad\Longrightarrow\quad
 u_0T_j^2-u_1T_jB_j+u_2B_j^2=0 .
\tag{3}
\]
For affine equations use the corresponding degree-one cross
product. Neither substitution divides by \(T_j\). Applying both
when needed removes some artificial reduced solutions of the
first scalar elimination alone. With no completion, the two
original scalar/marked eliminants and the fourth equation are
unchanged.

## 3. Why a rational hull must be reducible

For \(\theta\) integral at \(17\) with residue outside
\(\{6,-1\}\), §1 rules out all actual tuples without using any
Galois assumption. At residue \(6\), any possible tableau must
have the unique lift of the zero residue among the first five.
At infinity it must have the unique nonintegral root among them.
More precisely, no omitted label can belong to that exceptional
root's orbit under the actual proper splitting-field group over
\(K=\mathbb Q(\theta)\). Otherwise precompose the valuation
by an automorphism sending that omitted label to the
exceptional root, as in the [projective proof](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-projective-seventeen/README.md#1-transport-the-five-actual-stage-roles).
Then every one of the tested five roles is usable and §1 yields
a contradiction. This already excludes an irreducible hull at
these two places, because its group is transitive on the seven roots.

At affine residue \(-1\), the reduction is square-free with
factor degrees \(1,1,1,1,1,2\), verified by the replay. For
rational \(\theta\) the base residue field is \(\mathbb F_{17}\).
In the splitting field over the completed local base, the
residue Frobenius lifts and permutes the distinct actual roots
with this cycle pattern. This is the ordinary unramified
simple-root lifting of a monic polynomial with square-free
reduction. Its restriction to the splitting field over \(K\)
is a transposition. If \(W_\theta\) is irreducible, the group
acts transitively, hence primitively, since the degree is seven.
The graph of conjugates of that transposition is invariant
under the group; its connected components are blocks, and there
is at least one edge. The graph is therefore connected.
Transpositions on its edges generate \(S_7\), so the group
is \(S_7\). The previous projective theorem excludes exactly
this case at residue \(-1\).

For an algebraic parameter the all-role tests hold at any place
with the indicated prime-field projective residue. The full
irreducibility conclusion also holds there: in the exceptional
residue \(-1\) one additionally needs odd residue degree over
\(\mathbb F_{17}\), so that the irreducible quadratic stays
quadratic and yields the transposition. No such extra premise is
needed in the other residues. For rational parameters at residue
\(6\), the necessary reducibility and the exact reduction type
\(1+6\) imply one rational root and one irreducible sextic,
and the rational root must be among the first five actual roles.
The reducible cases at residue \(-1\) and at infinity are not
excluded here.

## Replay

The wrapper patches the pinned exact projective role engine.
For the bivariate unit checks the standard mode forms a nonzero
Sylvester elimination polynomial by fraction-free determinants,
then verifies a unit univariate gcd at every irreducible factor
over the corresponding finite extension. The fixed Sylvester
size remains valid at a drop of the specialized leading degree.
The direct mode instead proves the ideal contains a nonzero
constant by exact Buchberger reductions. Both modes check
every role orbit, including all completion alternatives. A
small integer regression compares the Laplace head-block
formulas to dense determinants; the homogeneous diagonal row
formula uses \((r_j-r_i)(G-Fr_i)(G-Fr_j)\) for its three-column
minor up to the two appropriate head factors, never dividing by
\(F\). This is a written proof with exact arithmetic, not Lean-native.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
