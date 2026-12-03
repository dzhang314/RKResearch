# A rank-two clock calculation on the two consecutive singleton stages

**Theorem.** Let a lower-triangular Runge–Kutta tableau of rooted-tree order at least eight have at most ten original stages and common nonzero diagonal \(g\) over a characteristic-zero field. Assume there is no strict nine-edge path to an individually nonzero final weight. On the actual eight-edge spine, suppose the additional row admits a placement at 3 or 5. Orient the cover so the doubled label is 3; let \(x\) be this short end's opening ratio and \(y\) the opposite ratio. **Three explicit cubics in the same \(y\) vanish**:
\[
 M(g,x,y)=J(g,x,y)=L(g,x,y)=0 .
\]
Their tridegrees are respectively \((7,3,3),(9,3,3),(9,9,3)\). Moreover \(M,J\) are symmetric in \(x,y\). All three equations hold at the *same physical point*, without dividing by a middle clock difference or an interior output weight.

For each fixed nonzero \(g\), there are at most **18 distinct ordered opening-ratio pairs** across these placements, including when pairs are reported in original forward/reverse order. There are also at most 2,268 possible diagonals across the two placements. These are upper bounds on necessary scalar parameters, not tableau counts or existence claims. Other placements and nine-edge paths are outside the statement. This packet does not use a rank-three assumption on the three cubic coefficient rows or discard their common-factor branches.

## Why the carrier consists of exactly two physical coordinates

The [physical middle-level reduction](../sdirk-eight-depth-eight-three-polarized-marked-gates-native/README.md) supplies the genuine singleton clocks and grade-two accelerated column \(V_x\) and covector \(R_y\). The column begins at short label 3 and the covector ends at short label 5. In the short orientation \(N\) denotes its strict operator and \(C\) its clock. The other orientation uses the reversed word, transposed hops, and \(I-C\). In one orientation the starting column is \(\mathbf1\), in the other it is the literal vector \(b\); there is no signed normalization. Boundaries 4 and 5 are distinct **stages**, not necessarily distinct clock values.

The two columns \(NV_x,N^2V_x\) begin at labels 4 and 5 respectively. The two rows \(R_y,R_yN\) end at labels 5 and 4. Their product restricts to precisely the two singleton coordinates allowed at 4 and 5:
\[
 \begin{pmatrix}R_y\\R_yN\end{pmatrix}
 \begin{pmatrix}NV_x&N^2V_x\end{pmatrix}
 =\begin{pmatrix}W(N)&D\\D&M_{\mathrm{raw}}\end{pmatrix},
 \qquad M_{\mathrm{raw}}=0,\quad D=W(N^2)\ne0.
\]
Here all four entries use consistent head and terminal normalizations. The zero is physical support separation; nonvanishing is the [original off-centre noncancellation theorem](../sdirk-eight-depth-eight-offcentre-original-noncancellation/README.md). The determinant is \(-D^2\), so two actual stages are seen, not merely an abstract carrier of rank at most two. The earlier singleton-clock identities \(W(NCN)=c_4D,\ W(NNC)=c_5D\) recover both individual clocks. For the larger matrices below only the support bound is needed, so even a singular subpair would not invalidate their determinant identities.

## The two original rank determinants

At either end with starting vector \(z\), local strict operator \(N\), opening \(t\) and local clock \(C\), the singleton clocks at labels 1 and 2 are \(e=g(1+t)\) and \(f=g(1+2t)\). Define three grade-three inputs
\[
 Q_0=N^3z,\qquad Q_1=N(C-eI)Nz,\qquad Q_2=(C-fI)(C-eI)Nz .
\]
Each begins at local label 3: \(N\) advances the lower support bound, and a centered mark kills the entire indicated singleton even when edges skip a level. The three long-end inputs, read as covectors in short order, therefore end at short label 5.

For \(J\) pair these three long covectors with \(NQ_0,NQ_1,NQ_2\) from the short side. For \(L\) keep these very same rows and instead use the columns \(NV_x,N^2V_x,CNV_x\). Every column begins at label 4 or later: the last clock mark acts **after** the short strict hop. On the two recovered singleton coordinates that column is just \(NV_x\) multiplied respectively by \(c_4,c_5\); this construction remains valid if these are equal. Every \(3\times3\) matrix thus factors through the same two physical rows and has determinant zero. The maximal total grade of an entry is \(3+4=7\). No unearned clock at the doubled stage is used.

Transfer each entry by the rooted-tree word rules: the reflected long scalar profile is evaluated at \(1-X\), \(N\) acts by integration from zero minus \(gI\), and \(C\) by multiplication by \(X\). Multiply each reading by \(8!\); for each accelerated end use the genuine normalized quadratic with divided-power coefficients
\[
  \bigl(2g^2t^2(t-1),-2gt(2t-1)(t-2),2(t-1)^2(t-2)\bigr).
\]
This gives the three original integer tables in [original.json](original.json), removing only nonzero integer contents and powers \(g^0,g^6,g^5\) in order. The same transfer gives the preceding \(M\) from \(R_yN^3V_x\). The complete tables verify symmetry of \(M,J\). This also follows for \(J\) by transposing the pair matrix under scalar-profile reflection.

## Projection and count with degree drops included

The padded \(3\)-by-\(3\) input-degree Sylvester resultants of \(M\) with \(J\) and with \(L\), both eliminating \(y\), are nonzero integer constants times \(g^2 P(g,x),\,g^2 S(g,x)\). The complete genuine bidegrees of \(P,S\) are \((42,18),(42,36)\). A common finite \(y\) kills either padded determinant even when a specialized leading coefficient vanishes. Thus **both** full curves vanish at every prospective short ratio, not merely some member of a union of factors. No \(x\)-factor has been removed. Their bivariate gcd is one, so the resultant in \(x\) is nonzero over \(\mathbb Q[g]\) and has degree at most \(42\cdot18+42\cdot36=2268\).

The evaluations \(P(g,0),P(g,1)\) are coprime over \(\mathbb Q[g]\), hence \(P(g,\cdot)\) is nonzero for every fixed \(g\ne0\), with degree at most 18. To count ordered pairs, rather than just first coordinates, use the [multiplicity argument for the original cubic](../sdirk-eight-depth-eight-three-polarized-marked-gates-native/README.md). It is [not the zero polynomial in \(y\)](../sdirk-eight-depth-eight-cubic-opposite-head-fibres-native/README.md) for any \(g\ne0,x\). For \(d\le3\) distinct common finite roots at \(x_0\), their power rows through degree five are independent by the first \(d\) Vandermonde columns. They annihilate the specialized six-column Sylvester array. Complete them to an invertible constant row operation; the first \(d\) rows now have every entry divisible by \(x-x_0\). Thus \(P(g,x)\) has multiplicity at least \(d\) there, including at a degree drop. Summing gives the bound 18. Because \(M,J\) are symmetric, reflecting the orientation creates no extra list of original ordered pairs.

## Exact replay and scope

With python-flint, from this packet:
~~~
python3 -B certify.py | cmp - original-exact.txt
python3 -B direct.py | cmp - direct-exact.txt
python3 -B physical.py | cmp - physical-exact.txt
~~~
The generator works over the original integer polynomial rings. The separate direct route integrates ordinary monomial coefficients, checks the complete raw determinant tables on grids, and computes 2,744 exact padded six-by-six Sylvester determinants, including specializations with disappearing leading terms. The input grid bounds of 21 in \(g\), \(3,3\) in the two ratios for \(J\), and \(9,3\) for \(L\) follow by multilinearity of the determinant: the three classical columns involve respectively zero, one and two clock shifts; each accelerated column is cubic in its opening. The actual \(g\)-degree bounds of the two resultant calculations are \(3\cdot7+3\cdot9=48\). Finally the physical controls check the literal support, both three-by-three factorizations, both clock readings and the two-by-two pivot with repeated clocks, skipping edges, signed starts and silent output weights. These finite fixtures are not claimed to have order eight. The new packet is a written physical proof with original arithmetic replays, not an additional end-to-end Lean result.
