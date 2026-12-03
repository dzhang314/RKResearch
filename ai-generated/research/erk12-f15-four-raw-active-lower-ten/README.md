# Exact ordinary order ten on a physical 15+4 real ERK layout

This is a strict **nineteen-stage real explicit
Runge–Kutta method of exact ordinary order ten**.
It uses the [degree-eight old head](../erk12-f15-degree-eight-truthful-head),
with three lower taps changed, and four original
raw rows. One raw row is a separate transmitting
contact at an actual arbitrary-column old primitive.
This is a literal construction, not a stacked pair
of tableaux or a formal rank model. It does not
improve an order-twelve bound.

## 1. Two genuine weighted lower responses on one site

Use the same original nine old evaluation sites
and \(D\) as the pinned head. Add a tap
\(\eta q_x\) to the physical old \(y\)-row and
\(\beta_0 q_x+\beta_1 q_y\) to the physical
old \(h\)-row, in physical units. These taps
kill all children through five and leave the
true weight vectors through size six unchanged.
The actual old lower primitive interpolants
become
\[
 L_0=L^0_0-\eta P_y-\beta_0P_h,\qquad
 L_1=L^0_1-\beta_1P_h,
\]
where \(P_y,P_h\) are the literal degree-eight
old cardinals. This is an equality of actual
old primitive-difference maps, not an
imposed interpolation shape. All three later
old primitive rows retain their exact
arbitrary-column truth and separate strictness.

For an old polynomial \(L\) define the
three-vector \(F(L)_j=I((1-X) X^jL)\),
\(j=0,1,2\), with \(I=I_1\). Put
\(F_\alpha=F(L^0_\alpha)\), \(H=F(P_h)\),
and \(Y=F(P_y)\). Write
\(D_a(U)_j=U_j-a^jU_0\) for \(j=1,2\).
The two reflected singleton equations
for the actual second column require
\(\det(D_a(F_1),D_a(H))=0\).
The cubic terms in this expression cancel;
the remaining exact quadratic has positive
discriminant and two guarded real roots.
Choose the smaller, \(a\approx .64046728001704\).
The original \(H_1-aH_0\) is nonzero;
solve for \(\beta_1\) and the other equation
then holds by the quadratic. Independently
the determinant
\(\det(D_a(Y),D_a(H))\ne0\) determines
\(\eta,\beta_0\) in the first column. These
exact equations give
\[
                F(L_\alpha)_j=a^j F(L_\alpha)_0.
\]
The actual two amplitudes are both nonzero.
The three true taps and all clock/primitive
divisors are checked using outward signs,
not a floating residual fit.

## 2. Four original rows and actual adjoints

Set \(b_*=(1+2a)/3\) and use chronological
raw clocks \((a,b_*,e,1)\). Here \(e=2/5\)
is a different physical row from its old
counterpart. Integrate the twelve scalar
cardinals (nine old labels and distinct
offsites \(a,b_*,1\)) exactly. Split the
\(e\)-pool by assigning the raw contact
ordinary weight \(1/7\). All four actual
raw weights are live and the combined
scalar rule \(\widehat I\) integrates every
polynomial through degree eleven.

Index the six actual primitive modes by
their corresponding \(L\) and \(q\).
Set \(V(e)=0\) in all modes and on the
three offsite raw labels choose
\(\lambda_i V_i=I(L p_i)\), where \(p_i\)
is the degree-two offsite cardinal.
Thus every pure mode is paid through
mark two. In the two lower modes the
reflected singleton calculation further
gives \(V(b_*)=0\), because
\((1-X)(X-a)\) is an offsite cardinal
numerator at \(b_*\) and vanishes at
the sole reflected source \(a\).
The constant moment then fixes \(V(1)\);
writing any polynomial of degree at most
three as a constant plus \((1-X)\)
times a degree-at-most-two polynomial
gives exact pure tests also at mark three
for both lower modes. Set \(U=V-EL\);
the three true old later primitive sites
have \(L=0\) in every mode, so \(U(e)=0\).
The original raw old columns are
\((I_{\rm raw}-BE)D+\sum U^\alpha q_\alpha\),
with the separate strict raw block \(B\).

Let \(T_i=1-c_i\) at the raw clocks.
Normalize the taps by
\(M_{ji}=\lambda_j B_{ji}/\lambda_i\).
The only earlier nonzero taps before
the unit row are
\[
 M_{b_*,a}=T_a^2/(2T_{b_*}),\qquad
 M_{e,b_*}=T_{b_*}^2/(2T_e).
\]
The final row supplies
\(\lambda B=\lambda T\).
Then
\(d_1=\lambda TB-\lambda T^2/2\)
is supported on the actual \(e\)-row
and its coefficient is nonzero.
Its true \(e\)-input reads only \(b_*\);
this row kills the original lower pair
because \(V_{\rm lower}(b_*)=0\).
The \(T^2\)-defect
\(d_2=\lambda T^2B-\lambda T^3/3\)
kills the same lower pair: only \(a\)
could contribute, and
\(T_{b_*}=2T_a/3\) makes that entry
exactly zero; the terminal entry is
automatically zero. The \(e\)-tap from
\(b_*\) is live and there is no row
fusion. All nineteen literal rows are
checked strict and pairwise distinct.

## 3. Exact ordinary equality through ten

Let \(p_t=D\Phi_t^{\rm old}\),
\(q_t=(|t|/\gamma(t))X^{|t|-1}\),
\(h_t=q_t-p_t\), and
\(f_t=\Phi_t^{\rm raw}-Ep_t\),
where \(\gamma\) denotes tree density.
For each tree of size \(k\) and \(j\ge0\)
with \(k+j\le10\), we show the exact
marked equality, adding \(j\) leaves at
the root. The marked equality is also
equivalent to
\(\lambda C^j f_t=I(X^j h_t)\) whenever
\(\widehat I(X^j p_t)=I(X^j p_t)\),
because the old weights are on literal
evaluations. This latter scalar equality
holds for every \(j\le3\) used in the
inductive transport for \(k\ge7\);
\(p_t\) has degree at most eight,
and for \(k\le6\) both discrepancies
are identically zero.

If all root children have size at most
five, the nominal scalar values hold at
every output-support site, so scalar
exactness suffices. Otherwise there is
exactly one child \(t\) of size \(k\ge6\).
All other children, and any added leaves,
give a common scalar monomial \(X^m\)
times a quotient of densities. At the
junction the old primitive is \(I_s p_t\)
minus the actual primitive-mode terms;
the actual raw primitive uses \(I_c p_t\),
its \(U\) responses and \(B f_t\).
The pure tests cancel exactly. For \(k=6\)
only the lower modes occur, with \(m\le3\).
For \(k\ge7\) there are at most two marks,
within the pure budget for every mode.
The scalar bracket \(X^m I_X p_t\) has
degree at most eleven: \(p_t\) is exact
of degree five if \(k=6\), and otherwise
its degree is at most eight and \(m\le2\).
The remaining desired equation is
\[
            \lambda C^m B f_t=I(X^m I_X h_t).
\]

For \(k=6\) both sides are zero.
For \(k=7\) the actual raw \(f_t\) is in
the lower pair \(V_0,V_1\): a heavy
size-six child has zero subsidiary
discrepancy and its primitive degree
does not cause an interpolation remainder.
Both \(d_1,d_2\) kill that pair, as just
proved. For \(k=8\), only \(d_1\) is
needed. At the actual \(e\)-contact the
raw row reads the true \(I_eD\) plus
its one true \(b_*\)-contrast input.
All inputs there through size seven
give zero contrast because \(f_t=0\)
through size six and the lower pair
vanishes at \(b_*\). Thus every original
\(f_t(e)\) through size eight is zero.
For \(k=9\) only the canonical first
identity is needed.

Expand \(C^m=(1-T)^m\) and use these
adjoint payments. For each power \(T^r\)
that occurs they replace
\(\lambda T^r B f_t\) by
\(\lambda T^{r+1} f_t/(r+1)\).
The already proved marked tests on
the strictly smaller child transfer
that expression to
\(I((1-X)^{r+1}h_t)/(r+1)\): the
degrees \(k+r+1\le10\) and
\(\deg p_t+r+1\le11\) hold.
Fubini gives exactly the remaining
junction equation, since
\(\int_X^1(1-s)^r\,ds=(1-X)^{r+1}/(r+1)\).
This proves all original ordinary
order-ten equalities by induction,
not from enclosures of near-zero residuals.

Both independent literal rooted audits
cover all 1,205 conditions through
ten and separate 1,064 size-eleven
failures. The size-eleven chain is
positive with defect
\(3.1613469425129459120\cdot10^{-7}\).
Thus the complete method has exact
ordinary order **ten**, not eleven or
twelve. The purpose is the distinct
degree-eight, four-raw construction
and a tested low-order continuation.

## Replay

Python 3, SymPy and python-flint.
RK_RESEARCH_DIR should point to the earlier
pinned research folders for out-of-tree replay.

    set -o pipefail
    sha256sum -c MANIFEST.sha256
    python3 -B low.py | cmp - low.log
    python3 -B attach.py | cmp - attach.log
    python3 -B trees.py | cmp - trees.log
