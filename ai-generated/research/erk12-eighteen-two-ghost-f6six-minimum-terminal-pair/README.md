# The minimum-rank terminal opposite pair has a saturated nonzero exterior

**Scope.** Work over the reals at strict ERK order twelve and width
eighteen, with exactly two zero output weights, noninvariant \(f_6=6\),
\(r=2,k=2\), and minimum backward rank \(\dim L_5=4\).
The [core exit](../erk12-eighteen-two-ghost-f6six-minimum-r2-core-exit/README.md)
leaves one uniform living opposite-weight pair at clock one containing
physical terminal. This packet excludes its zero and identically-zero
exterior eliminants, and forces precise support and early mask placement
for the nonzero case. Both actual \(E_8\) ranks are covered. The nonzero
case itself remains open; there is no unrestricted lower-bound improvement.

Grades are rooted size minus one. Write \(c=A1,\ C=\operatorname{diag}(c)\),
\(B=\operatorname{diag}(b),\ Y=I-C,\ h=2bYA-bY^2\). Let \(s=e_p+e_{18}\)
denote the pair indicator, \(p<18,\ \sigma=Bs\), and \(U=G+\mathbb R s\),
where \(G=\ker B\) is spanned by the two actual internal ghost axes.
Let \(\Omega\) be the fourteen living rows off the pair. Gauge the true
head \(w\) to be zero on the support of \(U\). The
[minimum-rank ingress](../erk12-eighteen-two-ghost-f6six-minimum-r2-k2/README.md)
and the core exit give in both cases
\[
\begin{gathered}
 bA=bY,\quad \sigma A=hS,\quad Bw=hR,
 \quad \deg R\le2,\quad\deg S\le2\text{ (tight) or }3\text{ (untight)},\\
 F_3\subset U,\quad F_4=U+\mathbb R w,\quad F_5=U+wP_1,\quad
 F_6=U+wP_2,\\
 \operatorname{Ann}(E_6)=\mathbb R\sigma+hP_3,\quad
 \operatorname{Ann}(E_7)=\mathbb R\sigma+hP_2,\quad
 \operatorname{Ann}(\mathcal E_9)=\mathbb R\sigma+\mathbb R h .
\end{gathered}
\]
Here \(P_j\) means polynomials through degree \(j\), and
\(\mathcal E_j=E_6+\cdots+C^{j-6}E_6\).
In the untight case \(\sigma A\) kills \(E_6\) and has zero terminal
coordinate, giving the cubic form because \(\sigma_{18}\ne0\).
Always \(h\) vanishes on the pair and raw ghosts.
There are fourteen distinct \((c_i,w_i)\) on \(\Omega\): a duplicate
would give an off-pair localized contrast in
\(\operatorname{Ann}(\mathcal E_9)\), whereas \(h\) has at least five
labels. The same local rank (only the reads \(1,w\)) gives at most
two exterior rows at each numerical clock.

## 1. Scalar relation and genuine square

The unique first comparison relation in actual \(E_7=\mathcal E_7\)
has scalar part \(F=XP_*\), \(P_*=J_5\) or \(J_6+\tau J_5\), where
\(J_j\) is monic Jacobi for the weight \(X\,dX\).
Its actual equation is
\[
                   F(c)=F(1)s+g+wQ(c),\qquad g\in G,\quad \deg Q\le3.
\]
The square \(w^2\) belongs to \(K=\mathcal E_8\) whether or not
actual \(E_8\) is tight: in the untight case \(K=E_8\cap\ker\sigma\)
and \(w=0\) on both pair members. Its exterior equation is
\[
                       w^2=H(c)+wT(c),\quad \deg H\le8,\quad
                \deg T\le4,\quad H(0)=0.
\]
The anchor is at literal origin, which belongs to \(\Omega\).
If \(\deg F=7\), its two comparison aliases \(F,XF\) reduce \(H\)
to degree at most six without increasing the head cut. We do
**not** use that smaller degree for \(\deg F=6\).

If \(Q=0\), fourteen distinct exterior features on at most seven
roots of \(F\) require seven double labels including zero. Paid
\(hP_9\) kills each \(h\) pool by Vandermonde. The nonorigin
zero-clock peer has \(w\ne0\), so \(Bw=hR\) gives \(R(0)\ne0\)
and nonzero \(h\) there, but \(h_1=0\). This contradicts balance.
Thus \(Q\ne0\); set \(E=F^2-FQT-HQ^2\), of degree at most fourteen.

## 2. Identically-zero case: actual first columns and the pencil

If \(E=0\) as a polynomial, \(Q\mid F\) by coprime cancellation in
\(F^2-FQT=HQ^2\). Set \(W=F/Q\); then \(H=W(W-T)\). If
\(\deg F=7\), the square gauge just proved gives \(\deg W\le4\)
and hence \(\deg Q=3\). If \(\deg F=6\), \(\deg Q\le2\)
would put the genuine nonzero scalar alias \(F=wQ+\text{core}\)
through grade six, contrary to anchored separation. Thus
\(\deg Q=3,\ \deg W=3\) or 4.

On \(\Omega\) the discrepancy \(W-w\) occurs only at roots of
\(Q\), and at most once at each numerical clock (the square allows
only \(W,T-W\)). Clear all actual masks by a true \(U\) correction
through grade four. There must be three mismatch clocks, otherwise
multiplying the corrected contrast by their hull of degree at most
two gives a nonzero scalar model with numerical zero through grade
six. At each of the three clocks the degree-two Lagrange mark of
the contrast is a nonzero multiple of a literal single exterior
axis in actual \(E_6\). The row \(h\) kills this axis, so \(Bw=hR\)
forces \(w=0\) there. All of \(F_6\) therefore vanish there.

If \(W(0)=0\), the first mismatch \(x\) is nonzero. Both the contrast
and its first clock mark are genuinely through grade five and
vanish on all strict predecessors. Hence \(J[W](x)=J[XW](x)=0\),
where \(J\) is primitive from zero. Since \(W/X\mid P_*\) has
degree at most three and \(x\) is an omitted nonzero root, this is
forbidden by the existing
[two-primitive Jacobi test](../erk12-eighteen-tight-reverse-all-live/README.md#two-paid-primitives-of-an-actual-factor-of-the-origin-model).

If \(W(0)\ne0\), the first of the three mismatches is literal origin
and the other two are distinct nonzero \(x,y\) in actual physical
order. Let \(t\) be \(X(W-w)\) with the clock marks of the same
core corrections. It is true grade five supported on just the
two nonzero mismatch sites. Its first strict zero output forces
\(J[XW](x)=0\). In the fixed \(P_*=J_5\) case,
\(W\propto J_5/((X-x)(X-y))\). The product of these first primitives
on all twenty ordered omitted pairs is \(809\bmod2267\) on a full
distinct split of \(J_5\). The product is symmetric in all algebraic
roots and its denominators (the fixed Jacobi coefficients and
integration through degree five) are units modulo the prime. Thus
no algebraic pair, and in particular no real pair, is a zero.

For \(P_*=J_6+\tau J_5\), the **actual** grade-six input
\((C-x)t\) starts at the later mismatch \(y\), so its advance
vanishes numerically at both \(x,y\). Write its actual
\(E_7=P_7(c)+U+wP_3\) representation; the scalar part must vanish
at both sites because \(w,U\) do. The difference between that
part and its exact primitive \(J[X(X-x)W]\) is anchored and has
five ordinary zero moments; hence it belongs to
\(\operatorname{span}(F,XJ_5)\). This pays the possible real
degree-seven leakage, rather than assuming model separation.
Since \(F(x)=F(y)=0\), the two constraints give
\[
 J[X(X-x)W](y)\,xJ_5(x)-J[X(X-x)W](x)\,yJ_5(y)=0 .
\]
For replay define
\[
 D(Z)=\frac{J_5(x)J_6(Z)-J_6(x)J_5(Z)}{Z-x},\qquad
 W_0(Z)=\frac{D(Z)-D(y)}{Z-y}.
\]
Adjacent Jacobi coprimeness gives \(J_5(x)\ne0\); \(D(y)=0\)
and \(W_0\) is a nonzero multiple of \(W\). Divide the first
primitive (using \(W_0\)) by \(x^2\), and the displayed determinant
by \(xy(y-x)\). These are exact polynomial divisions by nonzero
clock factors. The primitive integer polynomials \(D(y)\) and
the two gates have bidegrees \((5,5),(9,4),(10,8)\); the two
\(y\)-resultants have degrees 65 and 90 and exact monic gcd \(J_5^5\).
Their quotients retain degrees 40 and 65 and are coprime modulo 101.
The replay checks these arithmetic facts. Thus a possible common
projection root would force the forbidden \(J_5(x)=0\).
This closes \(E=0\) in both actual grade-eight ranks.

## 3. Nonzero case: exact saturation and actual detector support

If \(E\ne0\), each clock with \(Q\ne0\) gives at most one feature.
At each common root of \(F,Q\), \(E\) has multiplicity at least two
and there are at most two features. The fourteen actual features
saturate the degree exactly: degree fourteen, simple roots at the
ordinary singleton clocks, and double roots with two distinct real
amplitudes at every real common clock or other common root of the
two polynomials (there are no spare complex roots). Define
\[
 \Delta(x,w)=(F'-wQ')(2w-T)-Q(T'w+H')\bigm|_{X=x}.
\]
At a simple clock \(\Delta=E'(x)/Q(x)\). At a common clock with
\(w_1,w_2\), set \(g_i=F'(x)-w_iQ'(x)\). The leading coefficient
of the double root of \(E\) there is \(g_1g_2\ne0\), and
\(\Delta(x,w_i)=g_i(w_i-w_{3-i})\). Thus all these inverses exist.

The row of \(1/\Delta\) on \(\Omega\), zero elsewhere, kills
\(\mathcal E_9\). Its pooled reads with and without an amplitude
factor are the residues of \(F/E\) and \(Q/E\): at a common root
these are \(F'(x)/(g_1g_2)\) and \(Q'(x)/(g_1g_2)\), respectively.
The sums on \(wP_5,P_9\) are zero because the respective numerator
degrees are at most twelve. The row kills \(U\) by construction.
The only exterior-supported comparison annihilator line is \(h\).
Consequently \(h_i=\kappa/\Delta(c_i,w_i)\ne0\) at **every**
\(i\in\Omega\).

There are at most two dormant exterior rows, including the actual
origin: \(Bw=hR\) gives \(w=0\) precisely at a zero of \(R\),
and such a clock has only one possible physical feature.
In particular \(R(0)=0,\ Q(0)\ne0\). If \(\deg F=6\), then
\(\deg Q=3\) as above and the genuine moment
\[
             0<\int_0^1 XJ_5^2=b F(c)J_5(c)=h\,R(C)Q(C)J_5(c)
\]
requires \(\deg R=2\) by the paid \(hP_9\) moments.
The raw and pair reads disappear by zero weight and zero pool,
respectively, without removing any donor from the tableau.

Two exact smaller annihilators are also now available:
\[
 \operatorname{Ann}(E_5)=\mathbb R\sigma+h(P_4+\mathbb R w),\qquad
 \operatorname{Ann}(E_4)=\mathbb R\sigma+h(P_5+wP_1).
\]
These inclusions are genuine paid tests. Multiplication by \(h\)
is injective on exterior vectors, where the displayed comparison
banks have ranks 6 and 8 by true separation in \(E_4,E_5\)
and the exact restriction kernel \(U\). Adding the independent
row \(\sigma\) on the pair exhausts the ranks 7 and 9.

## 4. The literal masks are at 2,3 and either 4 or 5

Use the principal matrix \(N=A_{\Omega\Omega}\) in original order.
A scalar input \(f(c)\) through degree five can be cleared on
all masks by genuine \(U\subset F_4\). Its strict exterior
advance is \(Nf(c)\), with nominal model \(Jf\); at an exterior
dormant its \(F_6\) correction is zero. If at most two distinct
nonzero exterior clocks \(a\) precede an exterior dormant at
nonzero \(x\), the actual cleared test \(X\prod_a(X-a)^2\) costs
at most five and has positive primitive at \(x\), contradiction.
This positivity remains valid for negative \(x\) by scaling
the interval to \([0,1]\). Also the first two nonorigin exterior
rows cannot be unequal amplitudes at the same clock \(a\):
the cleared test \(X(X-a)\) would give zero strict advances,
with the same nonzero primitive \(-a^3/6\) and corrections
equal to \(w\) times the same affine value from \(F_5\).
The two amplitudes cannot satisfy both equations.

For a source \(u=e_g\) or \(s\) (with earlier member \(p\)),
\(Au\in F_5\). If its exterior flux \(w\) times an affine
polynomial is nonzero, all preceding exterior head clocks
must be roots of that polynomial. There can be no preceding
nonorigin dormant, and at most one preceding exterior head
by the preceding tests. Including origin and up to two other
mask sources gives a physical position at most five.

If the latest mask source were a raw ghost later than five,
its column would lie in \(U\) with support strictly after it.
Only terminal is available, whose individual axis is not in
\(U\); the whole column would be zero. Since its ordinary
weight is zero, deletion then preserves full order, contrary
to the width-eighteen floor. If the latest source were \(p>5\),
the same support argument would give \(As=Ae_p=0\).
Move this unused coordinate to immediately before terminal,
keeping all other rows in order. This is a strict reindexing
since it is not a donor. The actual \(bA\) is exact for weight
\(1-X\) through rooted size eleven but now has zero weights in
both last positions. This violates the
[weighted size-eleven floor](../../lower-bounds/paid-beta/08-ORDER-ELEVEN-THRESHOLD.md),
which requires the first weighted row to reach position seventeen.
Hence all three mask sources are in physical positions 2–5.

Finally not all three exterior fluxes are constant multiples of
\(w\): otherwise for every scalar \(f\) of degree at most three,
\(Nf(c)-Jf(c)\) would be a constant multiple of \(w\), using the
true uncorrected \(F_4\) discrepancy and removing the actual
mask taps. Let \(a\) be the first nonzero exterior clock and
\(b\) the first subsequent distinct nonzero clock. The cleared
inputs \(X(X-a),X^2(X-a)\) give zero strict outputs at both.
The first primitive at \(a\) is nonzero; the two at \(b\)
cannot both vanish. The two primitive ratios would be equal,
giving \(3(b/a)^2(b/a-1)^2=0\), impossible. The exterior slope
functional on \(U\) is therefore nonzero. Its kernel contains
\(F_3\) because \(AF_3\subset F_4\); hence \(f_3=2\) and it is
exactly \(F_3\).

Physical 2 cannot be exterior because the actual quadratic
defect \(d=Ac-c^2/2\) has \(d_2\ne0\).
If 3 were exterior, \(Ad\) and \(d\) would vanish there;
then \(A_{32}=0\) and \(c_3=0\), a forbidden second exterior
origin feature. So the three sources are at \(2,3\) and
\(4\) or \(5\). The \(F_3\) projection on physical 2–3 has
rank two: use \(d,Ad\) if \(A_{32}\ne0\), and \(d,Cd\)
otherwise (two origin-only rows must have distinct nonzero
clocks, or be duplicate). The slope is therefore nonzero on
the third source. If it is row 5, its affine flux vanishes
at the first exterior clock at row 4 by strictness. In the
untight case the ghosts are physical 2 and 3, so \(p\) is
precisely the third source.

Replay requires Python with SymPy. The stock Lean companion
checks the fixed split residues and modular cofactor gcd.
The rooted support, exact causal tests and rank implications
are mathematical, not a native theorem about tableaux.
