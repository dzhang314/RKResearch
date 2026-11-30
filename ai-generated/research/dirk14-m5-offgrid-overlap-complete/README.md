# Original real DIRK14 M5: complete exclusion of escaping off-grid overlap

**Theorem.** No original real order-14 ordinary DIRK width-19
tableau in the full-\(E_{11}\) \(M_5\) gain has all the following
properties: \((k,z)=(2,2)\), all numerical \(q\)-pools zero,
\(f_5=4,\ f_4=2,\ F_4\ne U_f\), and the actual second pure
direction overlaps the head at a clock \(\tau\) with
\(G(\tau)\ne0\).
This includes every node-local or multiclock \(D_3\),
a numerical terminal repeat, and either physical timing of the
two opposite amplitudes at \(\tau\). It does not address overlap
at a \(G\)-root, invariant \(F_4\), nonzero numerical \(q\)-pools
or the other double gains. It is not an unrestricted new
stage bound.

The essential strengthening is that the half-clock is a
**virtual corrected scalar evaluation** for any rank-one
discarded advance. It is not claimed to be an actual stage,
an actual correction source, or the numerical clock of
a surviving head.

## 1. The genuine original-to-retained interface

Use the literal class model of the
[off-grid overlap roof theorem](../dirk14-m5-two-two-zero-pool-escaping-offgrid-overlap/README.md),
§§1–3, but do **not** impose its singleton-effective-clock premise
from §4. It proves actual \(E_9=\operatorname{Ann}U_r\) and
\(M_4=U_r\). With original reversed
\(Y=1-C,\ N=A^{\mathsf T}\),
class sum \(\pi\), last-reverse/first-forward physical
insertion \(E\), and \(Q=I-E\pi\), the retained matrix
\(N'=\pi N E\) is genuinely lower triangular.
The actual \(\beta=\pi b\) is nonzero only at the eight
literal clean classes of the fixed Lobatto grid, exactly
one ordinary-active class at each numeric clock.
The literal first reverse row is at \(y=0\) and has \(W=0\)
for \(W=\pi q\); the weighted \(y=1\) clean is last
in the retained chronology. Denote the six proper weighted
retained clocks in actual reverse order by \(y_1,\ldots,y_6\).
The missing proper normal head, if any, has its clean last
in that order, so \(W\ne0\) on each first-five proper clean.
No guard is needed on which other actual rows share a
numerical clean label, or where their two off-grid amplitudes
occur.

Because \(Q\) is clock-local with image \(U_r\) of
dimension two, and the true nonzero cubic \(d\in M_3\)
has \(Nd\in M_4=U_r\), the map \(\pi N|_{U_r}\)
has image of dimension at most one. If this map is zero,
the anchored scalar polynomial \(f=y(y-a)\), \(a=y_1\),
gives a contradiction already: its retained input is
zero through the first proper clean \(a\), the original
degree-two primitive error is in \(M_3\subset U_r\),
and \(Jf(a)=-a^3/6\ne0\).
Thus there is a common nonzero output \(H=W L(Y)\),
\(\deg L\le1\), since \(N U_r\subset M_5=U_r+qP_1\).
There is a real linear functional \(\Gamma\) on the
polynomials of degree at most six such that
\(\pi NQ(bp)=\Gamma(p)H\). This notation does not
restrict the physical locations entering \(Q(bp)\).

For every anchored \(\deg p\le6\) we therefore have the
exact paid reads
\[
 N'(\beta p)=\beta Jp
       +W\sum_{j=4}^6 p_j R_j(Y)-\Gamma(p)H,
 \qquad \deg R_j\le j-3,\qquad N'W\in WP_2 .
 \tag{1}
\]
For \(j=1,2,3\) the uncorrected errors vanish in the
quotient by the actual \(M_4=U_r\), and for \(j=4,5,6\)
the bands are precisely \(M_5,M_6,M_7^0\).
The last raw error is terminal-zero because the literal
reverse origin is zero.
The genuine headed advance in (1) spends \(q\in M_5\),
\(Nq\in M_6\), and the fact that \(N'W-\pi Nq\)
belongs to \(\pi NU_r\subset WP_1\).
There is no advance of \(Y^2WL\) or any unidentified
grade-eight/nine refund.

## 2. Causal normalization of the whole scalar correction

Set \(a=y_1\), \(h=a/2\),
\(f=y(y-a)\), and \(g=f(y-h)\).
The entire input \(\beta f\) is zero through the first
proper clean. Its actual output equation in (1) at \(a\)
says \(\Gamma(f)H_a=\beta_a Jf(a)\ne0\).
Strictly before \(a\), both the input and the scalar
primitive are zero; since \(\Gamma(f)\ne0\), this proves
\(H=0\) on that whole earlier retained prefix.
The analogous true cubic test gives
\(\Gamma(g)H_a=\beta_a Jg(a)=0\), since
\(Jg(a)=a^3(2h-a)/12=0\); therefore \(\Gamma(g)=0\).

Define the virtual functional
\[
   \Gamma_0(p)=c\,p(h), \qquad c=\Gamma(f)/f(h)\ne0.
\]
Both functionals agree on \(f,g\). Write
\(\Delta=\Gamma-\Gamma_0\).
On the first three anchored powers, \(\Delta(f)=\Delta(g)=0\)
gives
\[
 \Delta(y^2)=a\Delta(y),\qquad
 \Delta(y^3)=(a+h)\Delta(y^2)-ah\Delta(y)
                       =a^2\Delta(y).
\]
Put \(\lambda=\Delta(y)/a\) and
\(\mu_j=\Delta(y^j)-\lambda a^j\) for \(j=4,5,6\).
For all anchored \(p\) of degree at most six,
\[
                \Delta(p)=\lambda p(a)+\sum_{j=4}^6 p_j\mu_j .
\]
Apply just the retained rank-one repair
\[
             N_* x=N'x+H\,\lambda x_a/\beta_a .
\]
It is lower triangular because \(H\) is zero strictly
before its actual source row \(a\); it also preserves the
literal reverse first row and all labels.
With \(R_j^*=R_j-\mu_j L\) and \(L^*=cL\), (1) becomes
\[
 \begin{split}
 N_*(\beta p)&=\beta Jp+W\mathcal R_*(p)(Y),\\
 \mathcal R_*(p)(y)&=\sum_{j=4}^6 p_j R_j^*(y)-p(h)L^*(y),
 \quad \deg R_j^*\le j-3,\quad \deg L^*\le1,\qquad
 N_* W\in WP_2 .
 \end{split}                                                    \tag{2}
\]
Indeed the rank-one change to \(N'W\) lies in \(WP_1\),
and \(\mu_j L\) is always within the paid degree \(j-3\).
This is not an assertion that \(N_*\) is a transpose of a
Runge–Kutta method, nor that it preserves higher headed
reads. Equation (2), true causality, and the original
retained scalar/signed vectors are all that are used.

## 3. Canonical half-clock pencil with arbitrary signed-only head labels

The
[singleton arithmetic packet](../dirk14-m5-offgrid-singleton-correction-exclusion/README.md)
§§2 and 4 uses precisely (2), even though its own
chronological application had special head labels.
Normalize \(B_1=1,\ B_i=\beta_i/W_i\ne0\) for \(i\le5\).
Its same fourteen square prefix equations express all
coefficients and \(B_2,\ldots,B_5\) as affine functions of
\(t=[y^3]R_6^*\), for each of the 720 orders of the fixed
proper clean labels. The omitted first equation is identically
redundant here: subtract \(h\) times its degree-two input
from its degree-three partner to get the \(g\) equation,
which is exactly zero on both sides as \(Jg(a)=g(h)=0\).
Thus all fifteen true prefix equations hold as identities
of the formal pencil.

For \(j=3,4\) put \(P_j(y)=y\prod_{i=1}^j (y-y_i)\).
Any actual \(W\)-live, ordinary-silent row before the
\((j+1)\)st proper clean sees \(\beta P_j=\beta yP_j=0\)
through its entire causal prefix. Its numerical clock \(\rho\)
must consequently solve
\[
        \mathcal R_*(P_j)(\rho)=
        \mathcal R_*(yP_j)(\rho)=0.                       \tag{3}
\]
In particular their two-by-two constant/linear-in-\(t\)
coefficient determinant \(D_j(y)\) vanishes at \(\rho\).
At each first-\(j\) clean they are both proportional to
the affine \(B_i(t)\) by the true prefix equations, so
\[
           D_j(y)=\prod_{i=1}^j(y-y_i)\,K_j(y),
           \qquad \deg K_3\le0,\quad \deg K_4\le1 .
\]
The degree calculation is \(1+2=3\) for \(j=3\), \(2+3=5\)
for \(j=4\). This is the same general head elimination
as the
[fixed-pair packet](../dirk14-m5-offgrid-fixed-pair-exclusion/README.md)
§§1–2, but now on the one canonical scalar functional
\(p\mapsto p(h)\), not a list of actual signed correction
clocks. A shared head at one of \(y_1,\ldots,y_j\) is
ruled out directly by \(B_i JP_j(y_i)\ne0\) (true paid
fixed anchored primitive). This handles actual repeated
labels without division by any formal \(B_i(t)\) at a
nonphysical root.

The new exact replay verifies \(K_3\ne0\) at all 720 choices,
so no signed-only head can be earlier than the fourth
proper clean at **any real clock**. Thus the first-four
quadratic divided difference \(Q_4(t)=0\) for \(N_* W/W\)
is genuinely paid by scalar interpolation on those actual
prefixes, and \(\deg Q_4\le4\).
Any signed-only head before the fifth proper clean would
then be in the fourth-to-fifth gap. Outside the first four
shared labels it must satisfy \(K_4(\rho)=0\).
Write \(K_4=k_0+k_1y\), verified not identically zero.
If \(k_1=0\) there is no such \(\rho\). Otherwise substitute
homogeneously \((X,Y)=(-k_0,k_1)\) in the two affine
equations (3); the exponents are 2 and 3, respectively.
The resulting affine in \(t\) polynomial from the **first**
head equation has nonzero fixed-degree \((4,1)\)
Sylvester determinant with \(Q_4(t)\) for every canonical
choice. This rules out the gap without reducing either
the real clock \(\rho\) or the formal real parameter \(t\).

Thus no signed-only head ever interrupts the actual
first-five proper clean prefixes, regardless of its real
location, numerical coincidence, or original physical
sign. The canonical first-five scalar interpolants now
pay the two quadratic divided differences for \(N_* W/W\)
on clean subsets \(\{1,2,3,4\}\), \(\{1,2,3,5\}\).
Their degree-(4,5) Sylvester determinant is nonzero by
the exact singleton arithmetic, also freshly replayed
in this packet on the same canonical coefficients.
This proves the stated original off-grid exclusion.

## 4. Reproduce and scope of the computation

```sh
bash replay.sh
lean -j1 M5OffGridOverlapComplete.lean
sha256sum -c SHA256SUMS
```

All direct mathematical endpoint manifests and replay
entries are byte-pinned. Optional FLINT agrees with
the independent stdlib modular arithmetic and integer
Bareiss calculations. Every actual proper-root
permutation maps to a checked permutation at either
of the simply split places 202751 or 202987 as in
the singleton packet; all fixed denominators and
the square scalar system determinant are units.
The new calculation checks the monic divisions, the
two quotient nonvanishings, and the fixed-degree
homogeneous Sylvester gate. The final polynomial
determinants are freshly replayed, with degree maxima
and leading coefficients audited. No unknown
coefficient, head location or \(t\) is reduced.
The module checks the abstract low-degree cancellation,
repair, and vanishing identities. It is not an
end-to-end kernel proof of the finite census or of
the original rooted stage theorem.
