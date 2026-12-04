# A three-moment obstruction on fourteen physical stages

**Result.** Throughout the real nineteen-stage late-surplus full-spread one-adjoint-escape ERK12 chart with head lengths \((2,3)\), a \(3\times3\) matrix of ordinary integrals must be singular. Its integrands come from a single polynomial \(P\) of degree at most six, not from the uncomputed last five tableau rows. The construction covers shared marker roots and repeated stages. On some shared-root branches \(P\) depends on a *measured weight-vector entry*, not on the clock catalogue alone. The criterion does not by itself exclude all its cases.

**Exact exclusions.** Let \(z=c_6/c_3\). No rational \(z\) in reduced form with \(\max(|\operatorname{num}z|,\operatorname{den}z)\le4\) occurs, nor does \(z=5/3\). This includes the full degree-65 field at \(5/3\), the degree-72 field and exceptional \(r=8\) at \(4\), and an independent short exclusion of the degree-50 field at \(3\). No claim is made for every rational \(z\) or for every algebraic inlet. The unrestricted real interval remains \(19\)–\(20\).

## 1. Why three moments must be dependent

In this proof \(X\) is the **physical** scalar variable on \([0,1]\), not the normalized inlet coordinate \(c_i/c_3\). Write \(Jp(X)=\int_0^X p(u)\,du\). Formal linear combinations of rooted trees through grade \(m\) have pairs \((\mathbf v,p)\) of numerical Butcher weight vectors and scalar model polynomials. The model is attached to the *formal combination*, not to the numerical vector in isolation. With grade equal to the number of vertices less one, extension acts by \((A,J)\); a clock mark acts by \((C,X)\), where \(C=\operatorname{diag}(\mathbf c)\). Both operations increase grade by one.

Let \(E_m^{[14]}\) be the span of numerical vectors restricted to the first fourteen stages and \(F_m^{[14]}\) the subspace obtained with scalar model zero. Call \(p\) a **prefix scalar alias** through grade \(m\) if some pair \((\mathbf v,p)\) has \(\mathbf v_{1:14}=0\). This definition does not require a unique numerical or formal lift. Projection of the **space of pairs** first to all polynomials of degree at most \(m\) (attained by the bush trees), then to the numerical prefix gives
\[
 \dim\operatorname{Alias}_m^{[14]}
       = (m+1)+\dim F_m^{[14]}-\dim E_m^{[14]} .
\]
The [global pure rank at grade eight is twelve](../erk12-nineteen-late-surplus-three-adjoint-forced-seventh/README.md); section 2 proves that the numerical prefix rank at that grade is fourteen. Thus there are at most seven independent scalar aliases on this prefix.

Five are available in advance. Put \(F(X)=X(132X^5-330X^4+300X^3-120X^2+20X-1)\). The [terminal calculation](../erk12-nineteen-aligned-five-seven-terminal-alias-ranks/README.md) gives a grade-six pair with model \(F\) and numerical value supported at 19, and four independent grade-eight global zero aliases
\[
 (1-X)F,\quad JF,\quad (1-X)^2F,\quad (1-X)JF .
\]
The first pair is an alias on this prefix but not a global zero alias: \(\int_0^1 F=1/42\), whereas all four global zero models integrate to zero by order. Every one of these five polynomials is anchored at the origin and lies in the common kernel of
\[
 M_j(Q)\coloneqq\int_0^1 X^j(1-X)Q(X)\,dX,\qquad j=0,1,2 .
\]
Indeed the polynomial multiplier has degree at most three. Applying its marks to any of the five original pairs costs at most grade \(8+3=11\), allowed by ordinary order twelve, and the resulting stage vector is zero since the terminal clock equals one. The three moment functionals are independent on the eight-dimensional space of anchored polynomials of degree at most eight: their restriction to \(X\mathcal P_2\) has positive definite Gram matrix for \(X(1-X)\,dX\). The five known aliases therefore span **exactly** this kernel.

Now let \((\mathbf v,P)\) be *any* genuine pair through grade six, with \(\mathbf v_{1:12}=0\). By explicitness and \(A_{14,13}=0\), all of \(A\mathbf v,\ CA\mathbf v,\ A(C\mathbf v)\) vanish on the first fourteen physical stages. For the third vector the marked input is still zero on the first twelve; for the second it is the already zero output that is marked. Their scalar models are \(JP,\ XJP,\ J(XP)\), their grades at most \(7,8,8\). All three polynomials are anchored. Since the prefix can add at most two independent directions to its five known aliases, necessarily
\[
            \det\big[M_j(JP),\ M_j(XJP),\ M_j(J(XP))\big]_{j=0}^2=0. \tag{1}
\]
The same necessity holds simultaneously for *all* such pairs: collect their moment columns in one matrix of rank at most two. It follows from the grade and support of any chosen lift, not from subtracting numerically indistinguishable rows. This argument never fixes the determinant of a full tableau.

## 2. Account for every one of the fourteen physical reads

A clean stage is one where all five [invariant dirty indicators](../erk12-nineteen-full-spread-r2-lower-core/README.md) vanish. The indicators are pure even at grade six. Each represents a single clock/status block, and distinct blocks have disjoint support, even if their clock values happen to agree. Let \(\mathbf w\) be the **genuine pure** grade-five head with the convention \(Q(c_i)w_i=F(c_i)\) on cleans, choosing the corresponding normalization of the known nonconstant affine \(Q\). The literal origin has \(w_1=0\). Physical 13 and 14 are clean because their [nonzero compensated scores are off the double](../erk12-late-surplus-two-layer-u-first-complete/README.md). They are at distinct measured clocks \(a,b\), can be interchanged, and satisfy \(A_{14,13}=0\). The [rigid physical census](../erk12-late-surplus-two-three-rigid-final-seven/README.md) then gives the following exhaustive list. The half and double are denoted by \(u,v\); \(\xi\) is the possible shared root of \(F,Q\).

| Shared-root case | First 12 physical reads | Clean labels among first 14 | Last independent read when only eight clean labels occur |
|---|---|---|---|
| None or inactive | Seven different cleans, five dirty representatives | 9 | Not needed |
| Active at \(u\), or at \(v\) with an early clean there | Seven different cleans, five dirty representatives | 9 | Not needed |
| Active at \(a\) or \(b\) | Seven different cleans, five dirty representatives | 8 | Early clean and later measured clean at \(\xi\) have different \(w\) |
| Active, unmarked \(\xi\) | Seven clean stages at six labels, five dirty representatives | 8 | The two early clean values at \(\xi\) differ |
| Active at \(v\), with an extra early dirty representative | Six different cleans; six dirty positions in five statuses | 8 | The two early dirty values at the same clock and status differ |

In each row one has five independent dirty status constants. Scalar polynomials of degree at most eight prescribe arbitrary values on the nine (respectively eight) distinct clean labels. When only eight labels occur, the extra read listed in the table is independent of all those polynomials and status constants because they agree on the indicated pair while \(\mathbf w\) separates it. Thus in every case the count is \(9+5=14\) or \(8+5+1=14\), proving \(E_8^{[14]}=\mathbb R^{14}\).

For clarity about the third row, the [shared clean-pool determinant](../erk12-late-surplus-two-three-shared-clean-pools/README.md) of the unweighted and \(w\)-weighted \(B,g\) scores is nonzero at the active root. At \(\xi=a\) or \(b\) exactly one earlier clean and the corresponding one of physical 13,14 can contribute: the other measured clocks differ, physical 18 has \(B=g=0\), and 19 is removed from these pools. Equal readings on the two would make this determinant zero. The fourth and fifth rows use the distinct readings proved by the rigid census itself, in the last case from its nonzero dirty-pair residual. Merely counting a duplicated clock without these weight-vector differences would not establish rank fourteen.

## 3. Construct the polynomial from the actual early prefix

If seven distinct clean labels occur in the first twelve, take the degree-at-most-six interpolant \(P\) of \(w_i\) at those seven labels. The pair with numerical vector \(P(C)\mathbf1-\mathbf w\) has model \(P\) and vanishes at those seven stages. Use the five actual grade-six status indicators to clear its five dirty entries, without any change of scalar model. In particular \(P(0)=0\). If \(\xi\) is shared and present, its interpolation datum is \(w_i\) at the actual early representative; **do not** silently replace it by the polynomial continuation of \(F/Q\).

If there are only six distinct clean labels in the first twelve, take their monic hull \(H_6=\prod_j(X-c_j)\) as \(P\). The numerical vector \(P(C)\mathbf1\) already vanishes on all early cleans, including a duplicated clean if present. It is constant on each dirty status, even on the two equal-clock dirty representatives in the last row of the table. The same five status indicators therefore clear *all* its dirty entries. This is a different construction from the seven-point interpolant; it does not require any value of \(w\) at the shared root.

In the coprime case one may use monic \(Q=X-\xi\), with \(\mathbf w\) scaled accordingly. With the monic seven-point clean hull \(H_7\), the interpolant has the particularly useful form
\[
        P(X)\coloneqq\frac{F(X)-F(\xi)H_7(X)/H_7(\xi)}{X-\xi}.
                                                        \tag{2}
\]
Here \(\xi\) is not an occupied clean label since \(F(\xi)\ne0\). If six old clean labels are fixed and only the seventh \(k\) is unspecified, write \(H_7=(X-k)H_6\). After multiplying (2) by \((\xi-k)H_6(\xi)\), its coefficients are affine in \(k\). Thus (1) gives a polynomial of degree at most three for \(k\) with this fixed inlet. This does not assert that the polynomial is nonzero for every inlet.

## 4. Exact arithmetic, including exceptional projections

For the arithmetic examples it suffices to check one simple place of each **whole irreducible** surviving characteristic-zero field. The [original inlet projection](../erk12-late-surplus-two-three-finite-inlet/README.md) and the [formal-root exclusion](../erk12-late-surplus-two-three-formal-root-exclusion/README.md) give \(M_{135}(z,r)=0\), \(r=c_8/c_3\); \(z=0,1,2\) are forbidden by the four distinct nonzero dirty clocks. For each tested rational \(z\) the replay factors the entire specialized polynomial over \(\mathbb Q\). All ordinary fibres in the height census have one irreducible degree-85 factor. The other factorizations, including multiplicities, are
\[
\begin{array}{c|l}
 z=3 &(r-4)^{35}H_{50},\\
 z=4 &r^8(r-8)^5H_{72},\\
 z=5/3 &r^{20}H_{65}.
\end{array}
\]
Here the three indicated large factors are irreducible. A zero \(r\) is impossible; at \(z=3,r=4\) the regular scalar fit has \(D(r)=0\). At \(z=4,r=8\) the original \(f_r(t),R_3(t)\) have reduced degrees three and six but their **characteristic-zero gcd is constant**, so the apparent exceptional component has no scale. We do not use a generic degree on that fibre.

For each large factor the replay exhibits a simple root over the chosen prime field. The original \(f_r,R_3\) retain degrees \(5,10\) and have linear common gcd in \(t=c_3\); the original \(A_2,Z_q\) retain degrees \(2,3\) and have linear common gcd in \(x=c_{10}/t\). Unit leading coefficients and the gcd bounds justify reconstructing these algebraic numbers at that place. The normalized marker root \(e=\xi/t\) always has \(F(te)\ne0\); an originally shared case is excluded *on these particular fields*, not in the general criterion. The [genuine charge and fifth-direction test](../erk12-late-surplus-two-three-z3-row-rank/README.md#1-recover-the-inlet-field-without-specializing-any-free-coefficient) gives two simple possible normalized clocks \(y,k\) at physical 11 and 12. For each the charge numerator and the fifth clean minor are nonzero; the true vanishing commutator forces \(A_{12,11}=0\), so both roots occur. All denominators used in forming that quadratic and its comparisons are checked at the same place; no arbitrary real coefficient is reduced. Equation (2) is symmetric in these two roots. All seven roots are converted back to **physical** clocks by multiplying their normalized values by \(t\) before taking integrals.

For \(z=5/3\) the degree-65 place gives determinant \(86\bmod107\); for \(z=4\) the degree-72 place gives \(35\bmod113\). For \(z=3\) it gives \(381\bmod997\), independently of the [original-row rank certificate](../erk12-late-surplus-two-three-z3-row-rank/README.md). The transcript gives the selected place and nonzero determinant for each remaining rational in the stated height range. Every place is a field-level nonvanishing certificate, not a sample tableau. The five constrained moments used in the arithmetic are \(d_i=\int_0^1 X^i(1-X)P(X)\,dX\), \(0\le i\le4\); changing the lift or adding a known terminal alias creates no spurious constraints. For example
\[
 M_j(JP)=\frac{\sum_{i=0}^j d_i-(j+1)d_{j+1}}{(j+1)(j+2)},\quad
 M_j(XJP)=M_{j+1}(JP),
\]
and \(M_j(J(XP))\) uses the same first formula with \(d_i\) replaced by \(d_{i+1}\). The checker verifies these agree with direct integration in every case.

This is a scoped proof with an exact arithmetic replay, not a new native Lean theorem.
