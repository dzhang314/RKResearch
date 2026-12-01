# A three-column tail obstruction to ordinary order fourteen with one proper repeat

No real 20-stage tableau in the stated old-bank/local-\(D_1\) fold
has ordinary order fourteen. The proof uses the true last **three**
ordinary columns, not a scalar density ansatz or failed fitting.
It needs neither the [nonvertical signed cap](../dirk14-seven-old-repeated-proper-signed-cap/README.md)
nor the exact four-clock rule. It allows an arbitrary order of
ordinary labels provided the earlier repeat is not in the last
three ordinary slots. This does not prove any unrestricted stage
bound.

## Scope: actual original inputs and two vertical pairs

Keep the seven literal old rows and their degree-four decoder,
the first two raw zero helpers, and the three literal restores of
the [repeated-proper fold](../dirk14-seven-old-repeated-proper-donor/README.md).
Both old endpoints have their original scalar output weights.
The early member of a live cancelling proper pair precedes all nine
ordinary rows and the latest pair member is the overall terminal row.
Each ordinary row has a nonzero weight. Exactly one ordinary
proper label occurs twice, its pooled weight is nonzero, and its
first copy is among the first six ordinary positions. All distinct
ordinary labels and the pair label are proper and otherwise
distinct. The signed scalar rule has degree-13 precision.
We assume actual \(D_0=0\) and actual local
\(d=D_1=w_i x^2/2\) on the two opposite live pair members
(their common reverse clock is \(x=1-c\)).
Neither a true \(D_2\) tie nor a later flag/rank assumption
is imposed.

Write \(X=1-c,\ U=2X-1,\ B(U)=U^2-1\).
For raw lower-triangular block \(N\), let
\[
 D_j=N^\top(wX^j)-wX^{j+1}/(j+1),\qquad h=N^\top d,\qquad g=N^\top h .
\]
The old/new defect lift and endpoint decoder identities are the
same as in the literal fold. For an original child of size
\(s\), the \(p\)-leaf padded output and the integrated-read
outputs all have size at most \(s+p+1\). Expanding
\(c^p=(1-X)^p\) gives exactly
\(\sum_{j=0}^p(-1)^j\binom pjD_j\) on each actual raw residual,
with the old lift understood. Therefore under order fourteen,
successively for \(p=1,2,3\),
\[
                   d\perp Z_{12},\qquad
                   D_2\perp Z_{11},\qquad D_3\perp Z_{10}.
\]
A unary residual is \(Nz_\tau\) plus an evaluated old
correction with endpoint factor and degree at most five.
The correction cancels first against local \(d\), then is
annihilated by \(h\). Thus
\[
                              h\perp Z_{11},\qquad g\perp Z_{10}.
\]
The earlier actual \(Z_7=\operatorname{ev}(BP_4)+\) two
helper units is unaffected by permuting and repeating distinct
proper evaluations here. The true larger bushes of sizes
8, 9, 10, 11 have profiles \(c^7,c^8,c^9,c^{10}\), and hence
extend the endpoint-factor space successively to \(BP_8\);
subtracting an old degree-four decoder polynomial cannot
change the leading coefficient. In particular \(h,D_2\)
annihilate \(BP_8\) and the two units, whereas \(g,D_3\)
annihilate \(BP_7\) and the same units.

There are nine distinct proper sites including the cancelling
pair clock. Multiplying pooled values by \(B\) and using
Vandermonde on nine sites proves **all** pooled entries of
\(h,D_2\) zero. Their actual supports are therefore just the
two vertical pairs. The pooled entries of \(g,D_3\) lie in
the same **one-dimensional** constant-cofactor space,
since the first eight ordinary Vandermonde moments vanish.
This step is purely about evaluation across distinct real
sites and does not use positive scalar weights.

## Three actual columns

Let \(y\) be the reverse clock of the last ordinary row.
Its column can reach only itself and the terminal pair row.
The true \(D_0,d\) equations, and \(d_f=w_f x^2/2\), give
\[
               h_y=-\frac{x^2w_y y^2}{4(x-y)}\ne0 .
\]
Indeed
\(w_yN_{yy}+w_fN_{fy}=w_y y\) and
\(w_y yN_{yy}+w_f xN_{fy}=w_y y^2/2\), and the early
pair row cannot tap this column. Thus this row is the later
ordinary repeat. Let \(z,a\) be the penultimate and
antepenultimate reverse clocks; they are distinct singletons
and differ from \(y,x\). At their columns \(h=D_2=0\).
The terminal tap also vanishes there, because \(h_j=d_fN_{fj}\)
after the early pair and \(d_f\ne0\).

For a column of clock \(b\), normalize ordinary taps as
\(\mu_i(b)=w_iN_{ij}/w_j\).
True \(D_0,d,D_2\) therefore require
\(\sum \mu_i(b) X_i^\ell=b^{\ell+1}/(\ell+1)\) for
\(\ell=0,1,2\), with no terminal term. At \(z\) only \(z,y\)
are reachable. Apply this to \((T-z)(T-y)\):
its required integral is \(z^2(3y-z)/6=0\); hence \(z=3y\).
Its \(y\) tap and cubic defect are then
\[
           \mu_y(z)=\frac{9y}{4},\qquad
           D_{3,z}/w_z=-\int_0^z T(T-z)(T-y)\,dT
                      =\frac{9y^4}{4}.
\]
The minus sign comes from actual action minus exact moment.

At \(a\) the three reachable ordinary sites are \(a,z,y\).
Their true first three moments give, by the \(y\) cardinal
and the vanishing cubic support polynomial,
\[
 \begin{split}
 \mu_y(a)&=\frac{\int_0^a(T-a)(T-z)\,dT}{(y-a)(y-z)}
           =-\frac{a^2(9y-a)}{12y(y-a)},\\
 D_{3,a}/w_a&=-\int_0^a(T-a)(T-z)(T-y)\,dT
           =\frac{a^2(a^2-8ay+18y^2)}{12}.
 \end{split}
\]
The earlier repeat and early pair cannot tap these columns;
the final pair taps have already vanished. Thus at both
singletons \(g_j/w_j=(h_y/w_y)\mu_y(X_j)\).
In particular \(g_z\ne0\) and the shared one-dimensional
pooled cofactor implies proportional ordinary \(D_3,g\)
at those two singleton labels. Their cross difference must
vanish. The exact factorization is instead
\[
 \frac{D_{3,a}}{w_a}\mu_y(z)-\frac{D_{3,z}}{w_z}\mu_y(a)
 =\frac{3a^2 y(3y-a)^3}{16(y-a)}\ne0 .
\]
Both \(a,y\) are strict positive proper reverse clocks,
and \(a\) differs from \(y,z=3y\). No division by a zero
helper, by a signed pooled weight of the cancelling pair,
or by a possibly vanishing \(g_a\), is taken. This is the
contradiction to true order fourteen.

## Replay

The symbolic replay is standalone with Python 3 and SymPy.
The second module is a finite exact coefficient receipt under
stock Lean 4.36.0; it does not formalize the full real theorem.
No Mathlib is required. The displayed theorem depends
analytically on the published literal old-bank restore and
original-tree lift described in the linked predecessor.

    sha256sum -c SHA256SUMS
    python3 -B replay.py | diff -u expected.txt -
    env -u LEAN_PATH lean -j1 PureTailReceipt.lean | diff -u expected-lean.txt -
