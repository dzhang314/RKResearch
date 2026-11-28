# Nine physical rows are sharp for a full size-six DIRK decoder

Let \(R\) be a nonzero commutative ring in which \(6!\) is a unit,
and let \(A\) be an \(s\)-row lower-triangular matrix over \(R\).
The actual clock vector is \(\mathbf c=A\mathbf1\). With the usual
stage elementary weights
\[
 \mathbf{\Phi}_\bullet=\mathbf1,\qquad
 \mathbf{\Phi}_{[t_1,\ldots,t_k]}=
 \bigodot_j A\mathbf{\Phi}_{t_j},
\]
a **dense size-six decoder** is an \(R\)-linear map
\(D:R^s\to R[X]_{\le5}\) satisfying
\[
 D\mathbf{\Phi}_t=\frac{|t|X^{|t|-1}}{t!},\qquad 1\le|t|\le6.
\]
Here \(t!\) is the product of its rooted subtree sizes. In particular,
the bush identities are the full monomial left inverse
\(D\mathbf c^j=X^j\) for \(0\le j\le5\); it is not enough to
have a decoder on just some pure coordinates or a single integral.

**Theorem.** Every such decoder requires **\(s\ge9\)**. The literal
compressed nine-row bank and decoder attain nine over every nonzero
commutative ring inverting \(12!\), in particular over every
characteristic-zero field. This is a decoder minimum, not a lower
bound for 18-stage order-twelve DIRK or for a separate partial
interface that never decodes the complete fifth-degree space.

## A field statement about the true residual flags

Work first over a field \(K\) with \(2,3,5\ne0\). Let
\(C=\operatorname{diag}(\mathbf c)\). Let \(E_j\) be the linear
span of all actual residuals
\[
 \mathbf{\Phi}_t-\bigl(|t|/t!\bigr)\mathbf c^{|t|-1},\qquad |t|\le j.
\]
Then \(AE_j,CE_j\subseteq E_{j+1}\). Adding a unary root or a
leaf at the same root maps each true zero-profile rooted linear
combination to another such combination. This proves the flag
inclusions, not just a formal multiplication of selected moments.
In particular if \(P\) has degree at most four, the actual defect
\(A P(\mathbf c)- (J P)(\mathbf c)\) is in \(E_6\) by the same
unary lift of matching bushes. Here \(JP\) is the zero-constant
algebraic primitive, with coefficients divided through 5 only.

**Claim.** Three distinct nonzero clocks imply \(\dim E_6\ge3\),
without assuming a decoder, nonzero diagonals, or positivity.
First, at least two distinct nonzero clocks imply \(\dim E_5\ge2\).
Indeed put \(\mathbf d=A\mathbf c-\mathbf c^2/2\),
\(\mathbf g=A\mathbf c^2-\mathbf c^3/3\). Both are in \(E_4\).
At the first nonzero clock \(\delta\), diagonal-only chronology
makes at least one nonzero. If \(\dim E_5=1\), take its carrier
\(\mathbf v=\mathbf d\) when nonzero and \(\mathbf v=\mathbf g\)
otherwise. It is nonzero at that first clock, where the other
vector is a multiple. The actual vectors \(C\mathbf v,A\mathbf v\)
are also in \(E_5\). Thus \(C\mathbf v=\delta\mathbf v\) and
\(A\mathbf v\) is proportional to \(\mathbf v\). Before the
second nonzero label, let \(t_i\) at any \(\delta\)-row be its
total taps into \(\delta\), including the diagonal. Then
\(d_i=\delta t_i-\delta^2/2\) and
\(g_i=\delta d_i+\delta^3/6\). Either \(\mathbf d=0\) and every
such \(g_i=\delta^3/6\), or \(\mathbf g=\lambda\mathbf d\) and
\((\lambda-\delta)d_i=\delta^3/6\). This gives the same nonzero
carrier value on every old \(\delta\)-row. At the first other
nonzero clock, the values of \(\mathbf v,A\mathbf v\) vanish and
hence the total taps into \(\delta\) vanish. The actual degree-one
and degree-two primitive equations then rely only on its own
diagonal: they demand incompatible values \(c_i/2,c_i/3\).

Now suppose \(\dim E_6\le2\) and there are at least three distinct
nonzero clocks. The preceding proof implies \(E_5=E_6=E\) of
dimension two; hence \(E\) is invariant under both \(A\) and \(C\).
A \(C\)-invariant subspace splits into its true clock supports:
the projectors onto equal-clock groups are interpolation
polynomials in the already invariant diagonal operator, not
higher rooted order conditions.

Let \(\alpha,\beta\) be the first two distinct nonzero labels,
and consider all rows before the first third nonzero label.
For \(P=X(X-\alpha)(X-\beta)\), both \(P(\mathbf c)\) and
\((XP)(\mathbf c)\) are zero on their entire causal input.
But at either \(\gamma=\alpha,\beta\), with the other label
\(\eta\), the corresponding primitive values are
\[
 (JP)(\gamma)=-\gamma^3(\gamma-2\eta)/12,\qquad
 (J(XP))(\gamma)=-\gamma^4(3\gamma-5\eta)/60.
\]
They cannot both vanish, since
\((3\gamma-5\eta)-3(\gamma-2\eta)=\eta\ne0\).
In particular \(E\) has a nonzero component on each of the
true supports \(\alpha,\beta\), one dimension each, and no other
components. On either support choose the nonzero primitive
above; the appropriate residual vector evaluated at **every**
earlier row of that same clock is the same nonzero constant.
Therefore the support carrier, with one global scaling, has the
same nonzero value across all repeats before the third debut.

At the first third distinct nonzero clock \(v\), do not borrow
any later row. Since \(AE\subseteq E\), its actual row annihilates
both carriers, forcing its total taps into \(\alpha\) and
\(\beta\) separately to vanish. Its earlier remaining clocks
are all 0. Since \(\mathbf d,\mathbf g\in E\), their entries at
\(v\) are zero, but then its own diagonal alone must equal both
\(v/2\) and \(v/3\). This contradiction proves the claim. Repeated
zero rows, repeated nonzero rows, and zero or unequal diagonals
were all allowed throughout.

## From the rank to the desired ring statement

Over a field the six decoded bush vectors are independent;
hence at least six distinct clock values occur (otherwise a
nonzero nodal polynomial of degree at most five gives a relation).
Also \(E_6\subseteq\ker D\), so \(\dim E_6\le s-6\). There are at
least three nonzero distinct clocks, and the claim gives
\(s-6\ge3\). For a general nonzero ring inverting \(6!\), choose a
maximal ideal and reduce the literal matrix and the six-by-\(s\)
coefficient decoder. The residue is a nonzero field where the
small factorial remains a unit. Every rooted identity survives
and in particular the full monomial left inverse still holds
over that field, so no assumption about distinct clock residues
is needed. This gives the same lower bound over the input ring.

The companion nine-row literal \(A,D\) have denominators
\(40236134400\) and \(1155\) with only primes \(2,3,5,7,11\).
All dense identities are exact and hence transfer wherever
\(12!\) is inverted. No upper for arbitrary rings inverting only
\(6!\) is asserted. `DIRK12DenseSixRankCore.lean` checks the
primitive value identities, including their cleared simultaneous
nonvanishing combination, and the arithmetic same-clock identity
on four Lean releases. The rooted-flag and rank-to-clock proof
above is mathematical, separate from the native scalar module.
