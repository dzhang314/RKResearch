# Original real DIRK14 M6 (1,2): proper headed nonclass clocks with a common pivot

**Exact scope.** Original real ordinary width-19 order-14 lower triangular
RK, full \(E_{11}\), true M6 double gain \(E_7\to E_8\),
\((k,z)=(1,2)\), nonlocal actual \(d\), live numerical \(q\), zero
numerical ordinary \(bw\) pools, and saturated \(f_5=4\) are assumed.
Let \(J_*=\gcd(G,S)\) have the two roots \(0,\rho\), with \(\rho\)
proper. Assume the actual \(\theta=\rho\) is headed, its actual trace is
genuinely not a coordinate-class algebra, and let \(i\) be its unique
clean ordinary-live raw. These are the exclusions proved here:

1. The raw ordinary selector is available, i.e. \(\ell_i=0\).
2. \(\ell_i\ne0,d_i\ne0\) and \(i\) is earlier in forward physical
   order than both other \(d\)-live raws of that clock.
3. \(\ell_i\ne0,d_i=0\). There is a unique \(d\)-live head raw \(h\).
   Let \(B\) be the other raw positions of that block (except \(i,h\)).
   We exclude if any \(\ell\)-live \(B\)-raw is after \(i\), or if
   \(\ell_h=0\), or if \(h\) occurs before the last \(\ell\)-live
   \(B\)-raw.

The complements to 2 and 3 are not assumed to have a common pivot.
These are necessary restrictions on this scoped chart, not an
exclusion of the entire saturated canceled-origin case.

## 1. Physical bookkeeping and the local phases

Use the [original ranks](../dirk14-m6-original-low-core-exits/README.md)
and [saturated signed fit](../dirk14-m6-one-two-zero-bw-nonlocal-saturated-head-fit/README.md).
Normalize \(f=G/J_*\) monic on the five uncanceled fixed proper
labels \(R\), with \(u=S/J_*\) scaled by the same constant.
Thus \(W=-f/u\) is the actual fitted rational head amplitude
and \(f,u\) are nonzero at each head. The seven other head
labels each have a single actual \(d\)-live ordinary-zero
raw, and every true ordinary-live row is clean.
At \(\rho\) two clean raws would have identical values on
all the numerical trace generators \(1,w,U_f\) and force
a class algebra. Hence there is just the raw \(i\).
All \(f\)-root proper rows are literal ordinary and \(d\)-live
singletons outside \(\rho\).

The local profile \(\operatorname{Ann}\ell|_\rho\) is generated
by \(1,w,U_f|_\rho\). It is of codimension one in the true
raw block. Let \(\mu=\mu_d(\rho)\ne0\); the true raw moments
on \(\rho\) are \(d(w^k)=\mu W(\rho)^k\), \(k=0,1,2\).
For \(\ell_i\ne0\), the grade-valid \(d U_f\subset
\mathbb R\ell\) equality implies \(d U_f=0\) pointwise
on this block, since \(U_f\) vanishes on the clean \(i\).
From here the local two phases use only the pointwise
zero, the three moments, and the actual dimension
\(\dim U_f|_\rho+3\). The proof of the
[three-moment classification §1](../dirk14-m6-one-two-zero-bw-h3-headed-nonclass-cut/README.md)
therefore applies without its \(h=3\) **chronology**.
In the \(d_i\ne0\) phase the three actual \(d\)-live raws
are \(i\) and two ghosts of nonzero distinct amplitudes;
none of the three amplitudes equals \(W(\rho)\).
The other coordinates are literal masks, the only \(\ell\)
support is on those three, and their \(\ell_j/d_j\) ratios
are all distinct. In the \(d_i=0\) phase there is exactly
one \(d\)-live head raw \(h\) of amplitude \(W(\rho)\),
and \(U_f|_\rho\) is precisely the hyperplane
\(\ker\ell_B\) supported on the remaining raws
\(B=\rho\setminus\{i,h\}\), with \(\ell_B\ne0\).
For any scalar/head trace \(p+wQ\), its restriction to
\(B\) satisfies
\[
       \ell_B(p+wQ)=-\ell_i p(\rho)
                         -\ell_h[p(\rho)+W(\rho)Q(\rho)].
\]
This exact relation follows from the annihilation of
\(1,w\) by the full \(\ell\); it does not use a sign or
claim the \(B\)-trace is a coordinate algebra.

## 2. Build the pivot and pay exactly one test at the local head

Seek \(R_5=f(c)+u(c)w+g,\ g\in U_f\) with the literal
\(CR_5\) supported only on the \(\rho\) block and
possibly terminal. Outside \(\rho\) this is true by
ordinary cleanliness and compensating exterior masks.
The origin disappears on multiplying by \(C\), and
its literal row is zero so it may be dropped from the
transpose source. Since \(bR_5=bf(c)\) raw, the true
reverse input \(b(1-C)R_5\) then acts through its sole
ordinary donor \(i\) at \(\rho\), unless shifted by
a multiple of \(\ell\). Such shifts only change the
genuine \(M_7^0=\mathbb R\ell+dP_4\) discrepancy
because \(N\ell\in M_7^0\) in the original flag. In
all listed cases the following constructions give
a literal \(i_*\) such that \(A(CR_5)\) is zero before
\(i_*\) while the shifted reverse advance is zero
after \(i_*\) (both in physical forward order).

**1. Available clean selector.** Here \(e_i\in\operatorname{Ann}
\ell\). Write \(1-e_i=g_0+a w\) in the local trace;
this is possible since it vanishes on the clean \(i\).
Pair \(d w\) with it. The \(d w\) pairing on \(g_0\in U_f\)
is zero by \(d U_f\subset\mathbb R\ell\) and \(\ell(w)=0\).
The two nonzero signed moments yield \(a=1/W(\rho)\).
By pairing \(d\) as well, \(d_i=0\). Thus \(R_5\) can be
compensated on \(\rho\) to \(f(\rho)e_i\); use \(i_*=i\).

Remove the actual clean \(i\) from the *analysis* of the
local head (not from the tableau). On the remaining block,
the unit and \(w\) are proportional modulo \(U_f\);
\(\operatorname{Ann} U_f\) on that block is spanned by
\(d,\ell\), because \(d(w)\ne0\) and \(\ell(w)=0\).
Apply the [physical dual separation](../dirk14-m6-one-two-zero-bw-h2-headed-nonproper-core/README.md)
to that block relative to \(i_*\). If late \(d\) is a
multiple of late \(\ell\), \(d-\alpha\ell\), normalized
by \(\mu\), is a genuine earlier detector \(\delta\)
reading \(1,W(\rho)\) on the unit and head. Otherwise
the cohort of actual late zero reads forces
\(V_4(\rho)=0\) in the original reverse model
\(bS_*+\gamma\ell+dV_4\), \(S_*(x)=\int_x^1(1-t)f(t)\,dt\):
no later raw there has a \(b\) contribution.
The dual argument also says any earlier inputs
\(p_0+wQ\) can be matched by \(U_f\) in the second
alternative, and this is possible in the first if
\(p_0(\rho)+W(\rho)Q(\rho)=0\).
Assign the headed \(\rho\) label to \(\Omega\) for
the earlier detector, otherwise to \(\Xi\).

**2. Three \(d\)-live raws with clean one physically first.**
Use \(i_*=i\); the forward source on \(\rho\) has
precisely the three nonzero signed carrier values
\(f+uw\), with every other raw removed by literal
mask axes. The actual reverse donor is just \(i\).
Both \(d\)-live ghosts are later than \(i_*\), and
their \((d,\ell)\) vectors are independent. Their
reverse zeros therefore give \(V_4(\rho)=0\).
Assign the headed \(\rho\) to \(\Xi\), and note
all earlier local raws are true mask axes.

**3. One \(d\)-live ghost.** The source \(R_5\) at \(h\)
is zero. Its value at \(i\) is \(f(\rho)\), and its
\(B\)-restriction, by true \(U_f\) compensation, can
be supported on one chosen \(\ell\)-live raw \(k\)
with value \(-\ell_i f(\rho)/\ell_k\). If such
a \(k>i\) exists, choose it and \(i_*=i\), with
the ordinary reverse donor unchanged. If \(h<i_*\),
use its literal earlier head and assign \(\rho\)
to \(\Omega\); if \(h>i_*\), the two independent
later rows at \(h,k\) force \(V_4(\rho)=0\), so
assign to \(\Xi\). For a scalar/head test, the
whole before-\(i_*\) part of \(B\) can always
be compensated because \(k\) is an available
later slot with \(\ell_k\ne0\).

If no such \(k>i\) exists, take \(k\) the last
\(\ell\)-live raw of \(B\), and \(i_*=k<i\).
In the stated exclusion either \(\ell_h=0\) or
\(h<k\). Removing the ordinary reverse donor
at \(i\) by adding a multiple of \(\ell\) leaves
all its raw support \(\le k\), exactly under these
guards. If \(h<k\), use the literal earlier zero
at \(h\) and assign the head \(\rho\) to \(\Omega\).
If \(h>k\), it is \(\ell\)-silent, so its actual
reverse zero gives \(V_4(\rho)=0\) and we assign
to \(\Xi\). For actual \(p_0+wQ\) tests, whenever
\(h<k\) require its earlier head value zero.
Whenever \(h>k\) we have \(\ell_h=0\).
Thus in both cases the needed \(B\)-sum is
\(-\ell_i p_0(\rho)\) and can be localized to
\(k\) by genuine \(U_f\). The same logic for
the output of a prefix-zero input sees
\(\ell_h\cdot\text{output}_h=0\), either by
true causality before \(k\) or by \(\ell_h=0\).

In cases 1–3 let \(Y=A(CR_5)\). The true \(T=I[xf]\)
scalar and \(F_7\) model yield \(Y(t)=T(t)\ne0\) on the
five proper \(f\)-root raws. All are after \(i_*\).
At a clean pivot the first denominator
\(\delta_*=T(\rho)/[\rho f(\rho)]\ne0\) is direct.
At the ghost pivot \(k\) of case 3 we use
\(\ell(Y)=0\) and the preceding control of
\(\ell_h Y_h\) to get
\(Y_k=-\ell_i T(\rho)/\ell_k\).
The actual first-support value \(Y_k=\delta_* (CR_5)_k\)
therefore gives the same nonzero literal diagonal.
The masked \(B\)-positions before \(k\) are causally
zero, with no assumption on their individual \(A\) entries.

## 3. True count-four through seven gates and the high count

Include the other seven head labels in \(\Omega,\Xi\) by
their actual side of \(i_*\). The paid earlier tests on
\(Y\) and the later reverse tests give
\(uT-fU_3=\Omega A_*,\ V_4=\Xi B_*\).
The \(f\)-root clean samples are the same five later
rows and give \(A_* B_*=\mathcal F_\rho/M\),
\(4\le j=\deg\Omega\le8\), exact degrees \(8-j,j-4\)
as in the [proper unheaded cofactor](../dirk14-m6-one-two-zero-bw-h2-proper-unheaded-complete/README.md).
All compensated input tests anchored at \(p_0(0)=0\)
and divisible by \(\Omega\) are literally zero before
\(i_*\) by §2. At a clean pivot, the actual grade-seven
commutator on the grade-five test forces \(p_0(\rho)=0\)
by its nonzero diagonal. At a ghost pivot, the commutator
is in \(F_7\subset V\), vanishes at ordinary \(i\), and
does not read through \(\ell_h\) before the pivot, by the
last paragraph of case 3. Thus its literal pivot output
is also zero, forcing the same \(p_0(\rho)=0\).
The original \(j=4,5,6\) tests and the separate
[true grade-seven primitive \(j=7\) fit](../dirk14-m6-one-two-zero-bw-h2-seven-head-primitive-fit/README.md)
now apply. The latter needs no evaluation at \(i_*\)
itself: its two scalar anchors are paid in the input
and the output tests are on genuine head and fixed
ordinary coordinates.

If \(j=8\), case 2 cannot occur since its \(\rho\) head
is later. In case 1 at the clean \(i_*\), choose
\(X_0\) on the local opposite block in \(\ker\delta\)
but with \(\ell(X_0)\ne0\); such a vector exists
because \(\delta(w)\ne0\), \(\ell(w)=0\).
Balance \(dP_2\) on the five fixed ordinary raws
with \(d_t X_t=-d(X_0)L_t^f(\rho)\) as usual.
The true \(E_8\) decomposition then has nonzero anchored
pooled \(H\in\mathbb R(L_6+L_7)\) for the grade-eight
commutator \(Z_8=(C-\rho)Y-AY\):
\(X\) is zero at the clean pivot and origin, and the
literal pivot \(Z_8\) is nonzero. At all earlier head
tests \(X=0\) in the detector sense. The same balanced
fit \((t-\rho)H/T\) with cap two at the five fixed
points is contradicted by the pinned rank determinant.
In case 3 with clean pivot \(i\), \(j=8\) implies
\(h<i\); take the ordinary-zero and \(d\)-silent
late \(k\) as the literal \(X=e_k\).
No fixed correction is needed and the same pinned
rank, or the stronger affine fit, contradicts its
nonzero high scalar. In both variants this remains
the actual \(E_8\), not \(F_8=B_8\).

In case 3 with ghost \(i_*=k\), \(j=8\) implies
\(h<k\), since otherwise it would be assigned to
\(\Xi\). At the latest forward \(b\)-live \(\rho\)
raw \(i\) there is no actual later \(\rho\) \(d\)
feed, and \(d_i=0\). Thus the original signed
suffix gate of the proper unheaded proof §4
literally applies: the only later genuine
\(d\) inputs are the \(f\)-root rows after \(i\),
and the ordinary inputs are the same rows,
the terminal and \(i\). It excludes \(m\le4\).
If all five fixed proper rows are after \(i\),
\(Y-\delta_*CR_5\) is zero at \(i\) and at
the earlier head \(h\); the true local model
\(1,w,U_f\), with \(W(\rho)\ne0\) at \(h\),
therefore puts its local residue in \(U_f\).
It can be compensated everywhere to have support
only on those five later fixed rows and literal
terminal. Hence \(AY_i=\delta_*Y_i\), nonzero,
and \(Z_{8,i}=-\delta_*T(\rho)\ne0\).
Choose any \(\ell\)-live \(B\)-raw as literal
\(X=e_r\in E_8\) (every \(B\)-raw is \(b=d=0\)),
zero on the actual head \(h\) and at \(i\).
The same anchored nonzero \(H\) and affine
five-sample fit are impossible. This completes
precisely the three listed scopes.

## Reproducibility and remaining cases

~~~sh
bash replay.sh
bash replay.sh direct
sha256sum -c SHA256SUMS
~~~

The exact two-mode replay verifies six direct source
pins and runs the signed local classification, all
low cutoff norms and all high/suffix determinants
from the pinned parent gates. No new arithmetic
input is assumed and no Lean is used.
The surviving nonclass geometry is either three
actual \(d\)-live raws with an ordinary-zero signed
ghost **before** the clean ordinary row, or one
\(d\)-live raw \(h\) with \(\ell_h\ne0\), all actual
\(\ell\)-live \(B\)-raws before the clean \(i\),
and \(h\) after the last such \(B\)-raw. In these
geometries the unmodified two sources need not
have a common tested cut. No conclusion about
that unresolved gap is inferred here.
