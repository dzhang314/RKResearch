# Original real DIRK14 M6 (1,2): the complete unheaded proper canceled core

**Exact scope.** Suppose an original real ordinary order-14 width-19
lower triangular RK tableau has full \(E_{11}\) and the true M6 double
gain \(E_7\to E_8\), \((k,z)=(1,2)\), nonlocal actual \(d\), live
numerical \(q\), zero numerical ordinary \(bw\) pools, and saturated
\(f_5=4\). Let \(J_*=\gcd(G,S)\) have the two roots \(0,\rho\)
with \(\rho\) proper. We exclude the case that the actual reverse-core
clock is this \(\theta=\rho\) and is **unheaded**, without assuming
an ordinary singleton selector, a genuine \(F_4\) head, or one sign
on the individual split ordinary weights. The proper **headed**
reverse clock and other original rank cells are not covered.

## 1. Literal masks and a causal common pivot

Use the [original flags](../dirk14-m6-original-low-core-exits/README.md)
and [saturated signed fit](../dirk14-m6-one-two-zero-bw-nonlocal-saturated-head-fit/README.md).
Normalize \(f=G/J_*\) monic on the five uncanceled proper fixed
labels \(R\), with \(u=S/J_*\) scaled in common, \(\deg u\le1\).
The eight heads are all exterior singleton raws, since \(\rho\)
is unheaded. They have \(w=-f/u\) and \(u\ne0\).
All ordinary-live raws are clean and the fixed ordinary pools
are \(\beta>0\); outside the actual \(\rho\) block each such row
is a singleton and all other nonhead axes belong to \(U_f\).
The literal origin is the ordinary singleton at zero and its
forward row is zero, even if a separate head uses numeric zero.

On the proper \(\rho\)-block the local trace is
\(\operatorname{Ann}\ell=\mathbb R 1+U_f|_\rho\).
The ordinary profile is the general raw \(b_\rho\), with
\(b_\rho(1)=\beta_\rho>0,\ b_\rho U_f=0\). Thus a local trace
with scalar value \(p(\rho)\) can be corrected by a true local
\(U_f\) vector to **any** physical profile killed by \(\ell\)
and with ordinary sum \(\beta_\rho p(\rho)\).
Here \(d|_\rho=a\ell\) for a real \(a\), since this is an
additional unheaded cancellation, and if \(a\ne0\) the trace
is necessarily a coordinate-class algebra (the saturated fit
§3). All weights in the following source are actual.

The common forward/reverse pivot \(i_*\) and a unit profile
\(\chi\) at \(\rho\) are chosen as follows.

* If a literal clean ordinary singleton selector is available,
  take its raw \(i_*\) and \(\chi=e_{i_*}\).
* For a doubled clean class use both raws \(i<j\), take
  \(i_*=i\) and \(\chi=e_i+e_j\). The only local reverse line
  is their difference. The reversal may move the entire
  ordinary contribution from \(j\) to \(i\) by adding a
  multiple of \(\ell\) before the transpose. This is valid even
  if \(b_i=0\), since \(N\ell\in M_7^0\).
* Otherwise the trace is nonclass and there is one ordinary-live
  raw \(i\). Two clean raws would have equal values on every
  trace generator and force the sole annihilator to be their
  pair difference, so there cannot be two. The present case
  has \(\ell_i\ne0\). If an \(\ell\)-live raw \(j>i\) exists,
  put \(i_*=i\) and \(\chi=e_i-\ell_i e_j/\ell_j\).
  If not, take the **last** other \(\ell\)-live raw \(j<i\)
  and \(i_*=j\), with the same \(\chi\). Such a ghost exists
  by the zero sum of \(\ell\). In this last subcase adding a
  multiple of \(\ell\) to the reverse input removes its
  ordinary donor at \(i\) and places all its remaining proper
  input on raws \(\le j\). No row is deleted or folded.

In all cases \(\chi\) is a genuine trace profile, equals one
on all ordinary-live \(\rho\) raws, and vanishes before \(i_*\).
Choose \(R_5=f(c)+u(c)w+g\) with \(g\in U_f\) so its local
profile is \(f(\rho)\chi\) on \(\rho\) and all exterior mask
axes are canceled. The true \(CR_5\) has support only at the
\(\rho\) profile and possibly at the literal terminal. The
true \(Y=A(CR_5)\in E_7\) has scalar
\(T=I[xf]\), \(I p(x)=\int_0^x p(t)\,dt\), pure part in
\(F_7=U_f+wP_3\), zero prefix before \(i_*\), and value
\(T(t)\ne0\) on all five proper fixed \(f\)-root rows.
Consequently each of those rows is strictly after \(i_*\).
The pivot diagonal is
\(\delta_*=T(\rho)/(\rho f(\rho))\ne0\).
For a clean pivot this is its literal scalar read.
If the pivot is the last other ghost \(j<i\), all
\(\ell\)-live raws other than \(j,i\) are strictly earlier.
At \(i\) the true \(Y_i=T(\rho)\), and \(\ell(Y)=0\);
hence \(Y_j=-\ell_i T(\rho)/\ell_j\). Causality at \(j\)
and the same nonzero factor in \((CR_5)_j\) give
the stated **physical diagonal**.

In forward coordinates the transpose is \(N=A^{\mathsf T}\).
The genuine \(N[b(1-C)R_5]\) has scalar \(b S_*(c)\),
\(S_*(x)=\int_x^1(1-t)f(t)\,dt\), and correction
in \(M_7^0=\mathbb R\ell+dP_4\). Its actual ordinary
input is \(b(1-C)f(c)\), since \(bU_f=bw=0\) raw.
Its origin contribution advances to zero (first row of \(A\)
zero) and its terminal contribution is zero. Apply the
appropriate local input shift by \(\ell\) described above,
which changes only the true \(M_7^0\) error. The resulting
reverse advance is actually zero at every forward row
strictly after \(i_*\). In all cases the five later fixed
ordinary rows are genuine reverse samples.

## 2. Counts four through seven with the actual pivot

Let \(\Omega,\Xi\) be the simple hulls of exterior heads
before and after \(i_*\), respectively; \(j=\deg\Omega\).
Here the pivot itself has no head. The two true cuts
give
\[
 uT-fU_3=\Omega A_*,\quad V_4=\Xi B_*,
 \qquad A_* B_*=\mathcal F_\rho/M ,
 \qquad \deg A_*=8-j,\quad \deg B_*=j-4 .
\]
Indeed their five fixed samples use \(d_t=M u(t)/
(f\Omega\Xi)'(t)\), and the last equality is exactly
the [five-point cofactor](../dirk14-m6-one-two-zero-bw-h2-canceled-origin-unheaded-offgrid/README.md).
\(\mathcal F_\rho\) is the fixed quartic interpolating
\(-\beta_t f'(t)T(t)S_*(t)\); the leading and sample
guards are unchanged. Thus \(4\le j\le8\).

For any actual matching input \(p_0+wQ+g\), anchor
\(p_0(0)=0\), choose its true local profile at \(\rho\)
to be \(p_0(\rho)\chi\), and compensate exterior masks
as usual. If \(\Omega\mid up_0-fQ\), all true raws
before \(i_*\) are zero. For \(p_0\in P_5,Q\in P_1\),
the genuine grade-seven commutator on this input has
zero value at the clean pivot; at a ghost pivot it
also has zero value, by \(\ell\)-orthogonality, the
scalar zero on the clean \(i\), and the earlier zero
prefix. Its literal first-pivot value is
\(-\delta_*^2 p_0(\rho)\chi_{i_*}\), so \(p_0(\rho)=0\).
This pays the original grade-five comparisons, and
their exact \(j=4,5,6\) exits. For \(j=7\), the
[grade-six match and actual grade-seven fit](../dirk14-m6-one-two-zero-bw-h2-seven-head-primitive-fit/README.md)
use \(p_0(0)=p_0(\rho)=0\) by construction. Only
the earlier head zeros of its \(A\) advance and the
same five fixed scalar samples enter its proof §2;
it makes **no** scalar read at the possible ghost
pivot. The three higher-degree quotient-norm tests
therefore exclude \(j=7\) too.

## 3. The last count when raw \(d\) is present at \(\rho\)

Put \(j=8\), so \(\Xi=1\) and \(A_*\) is a nonzero
constant. Take true \(Z_8=K_A(CR_5)\in F_8\).
Since \(CR_5\) is supported at numeric \(\rho,s\)
and \(Ae_s=0\), the exact expression is
\[
                    Z_8=(C-\rho)Y-A Y.
\]
If \(a\ne0\) in \(d|_\rho=a\ell\), the local trace
is a coordinate-class algebra, so the global \(V=\operatorname{Ann}\ell\)
is closed under coordinate products. All nontrivial
products of positive grades totaling at most eight
have their factors in \(E_7\subset V\).
The actual \(E_8\not\subset V\) must therefore come
from \(A(E_7)\); in particular in
\(N\ell=\gamma_0\ell+d L_4(c)\) the quartic
coefficient of \(L_4\) is nonzero. Otherwise \(N\ell\)
would kill actual \(E_7\) by \(M_6=\mathbb R\ell+dP_3\).

Now \(Y\) is literally zero at all eight earlier
heads. At proper \(\rho\) the \(d\) contribution of
\(Y\) is zero since \(d|_\rho=a\ell\) and \(\ell(Y)=0\);
the only other \(d\)-contributing raws of \(Y\) are
the five \(f\)-root rows. By the Cauchy formula and
\(\Omega(t)A_*=u(t)T(t)\), they have
\(d_tT(t)=M A_*/f'(t)\). Hence
\[
                  \ell(Z_8)=-M A_*[x^4]L_4\ne0,
\]
using the leading Lagrange coefficient on the five
distinct fixed samples. This is an actual pure error
read, not a rank inference on a numerical model.

Pick any literal \(\ell\)-live raw \(r\) at \(\rho\),
so \(d_r\ne0\). Set \(X_r=1\) and add the five
ordinary coordinates \(d_t X_t=-d_r L_t^f(\rho)\),
with \(L_t^f\) the degree-four fixed cardinals.
Then \(X\in\operatorname{Ann}(dP_2)=E_8\) and
\(\ell(X)\ne0\). As before, \(B_8+\mathbb R X=E_8\).
For the actual decomposition \(Z_8=p+U_f+wQ_4+\gamma X\)
the coefficient \(\gamma\ne0\), earned above.
Denote by \(p_X\in P_7\) the pooled ordinary interpolation
of \(X\) divided by fixed \(\beta\), and set
\(H=p+\gamma p_X\). The actual ordinary tests through
\(P_5\) and literal origin (untouched by \(X\)) give
\(H\in\mathbb R H_8,\ H_8=L_6+L_7\), **including the
possibility \(H=0\)**.

At all earlier heads \(X=0\). The quotient by \(\Omega\)
of \(up-fQ_4\) has degree at most one and on the five
fixed later rows has samples
\[
               A_* H(t)/T(t)+\lambda/(t-\rho),
                \qquad \lambda\ne0 .
\]
The correction is the actual balanced-cardinal evaluation:
up to sign \(\lambda=\gamma d_r f(\rho)/M\), with no
vanishing factor. By multiplication by \(t-\rho\)
and subtracting its scalar correction, \((t-\rho)H/T\)
must fit degree at most two. The [balanced rank determinant](../dirk14-m6-one-two-zero-bw-h2-offgrid-balanced-complement/README.md)
for \(H_8/T,tH_8/T\) then gives \(H=0\).
If the affine quotient fits the five remaining values
\(\lambda/(t-\rho)\), multiplication by \(t-\rho\)
gives a degree-two identity with the nonzero constant
\(\lambda\). Its value at \(\rho\) is impossible.

## 4. The last count when raw \(d\) is zero at \(\rho\)

Choose \(i_w\) the **latest forward actual ordinary-live**
raw at \(\rho\), the first such raw in inverse order.
It lies at or after the pivot. Let \(S\subset R\)
be the fixed proper \(f\)-root rows strictly later
forward than this \(i_w\); put \(m=|S|\).
The only possible true weighted suffix labels are
\(S,1,\rho\), with no other weighted \(\rho\) receiver
strictly later. All heads are earlier than \(i_*\),
and all actual \(d\) inputs at or later than \(i_w\)
are the \(m\) fixed proper rows of \(S\).
For \(m\le2\), the actual source hull of degree
\(m+2\le4\) on \(S,1,\rho\) is zero throughout the
weighted suffix. The primitive at \(\rho\) is
nonzero by the [marked reverse gate](../dirk14-m6-one-two-zero-bw-canceled-clean-reverse-debuts/README.md)
with its inverse-zero label and \(m+1\) proper marked
labels; there is no true signed discrepancy at
the \(d\)-silent row for that degree. This excludes
these counts.

For \(m=3,4\), write the normalized actual row
taps of \(N\) on ordinary labels as \(z_t=
b_t A_{t,i_w}/b_{i_w}\), \(t\in S\cup\{1,\rho\}\)
(with \(t=\rho\) referring to \(i_w\)). The original
ordinary reverse discrepancies through scalar input
degree four lie in \(M_5=dP_2\), so at this physical
\(d\)-silent row
\[
   \sum_{t\in S\cup\{1,\rho\}} z_t t^a
                         = (1-\rho^{a+1})/(a+1),
                             \quad 0\le a\le4 .
\]
The two **independent original paid inputs** \(d, Cd\)
are in \(M_4=dP_1\); their \(N\) advances belong to
\(M_5=dP_2\), zero on this same row. Using only real
suffix taps and \(d_t=M A_*/(f'(t)T(t))\) gives
\[
           \sum_{t\in S}z_t \frac{t^a}
                            {\beta_t f'(t)T(t)}=0,
                                    \quad a=0,1.
\]
There are no hidden \(d\) contributions from a
zero-\(b\) repeat. The fixed augmented matrix has
rank at least \(m+3\) (the number of unknowns is
\(m+2\)) at every actual \(\rho,S\), by the exact
finite arithmetic below. For \(m=3\), either signed
row together with the five ordinary rows already
gives a full minor; for \(m=4\), use both. Thus these
are true inconsistent systems, not repeated Fubini
constraints on one source.

For \(m=5\), every fixed \(f\)-root is later forward
than **all** the actual ordinary-live \(\rho\) raws.
Let \(\lambda_0=T(\rho)/(\rho f(\rho))\ne0\).
Since all heads precede the pivot, \(Y-\lambda_0 CR_5\)
can be compensated by \(U_f\) to be supported only
on the five \(f\)-root singletons and literal terminal:
at \(\rho\) its genuine trace has scalar zero, at
heads its literal value is zero, and at the literal
origin both inputs vanish. At each ordinary-live
raw of \(\rho\), \(AU_f\) has zero value (actual
grade at most six, clean), \(Ae_s=0\), and no later
\(f\)-root tap is available. Thus
\((A Y)_i=\lambda_0 Y_i=\lambda_0 T(\rho)\) at every
such raw, regardless of splitting or signs.
The actual pooled \(Z_8\) mass at \(\rho\) divided
by \(\beta_\rho\) is \(-\lambda_0 T(\rho)\ne0\).
Choose any literal \(\ell\)-live raw \(r\) at
\(\rho\); now \(X=e_r\in E_8\) with no fixed
correction since \(d_r=0\). The same pooled model
has \(H\in\mathbb R H_8\setminus0\), and the affine
quotient samples on the five fixed proper roots
are \(A_* H(t)/T(t)\). The already pinned
degree-three/four rank on \(H_8/T,tH_8/T\)
in particular prevents \(H_8/T\) from being affine.
This completes the last \(m\), and proves the
unheaded proper canceled chart impossible.

## Replay

~~~sh
bash replay.sh
bash replay.sh direct
sha256sum -c SHA256SUMS
~~~

Both modes verify seven exact endpoint manifests and rerun
the pinned lower/high fixed gates. The new matrix gate
uses two modular Gaussian versus integer-cleared Bareiss
determinants at four complete split primes, covering all
60 size-three and 30 size-four assignments per prime.
All fixed denominators are checked there, and every
characteristic-zero assignment of the six proper roots
reduces to an exhausted assignment (429 is a unit and
the roots split distinctly at each chosen prime).
The unknown tableau taps are not reduced; a nonzero
fixed minor in characteristic zero follows from its
nonzero residue. No Lean is used.
