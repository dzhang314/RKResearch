# The last retained-bad F11 contact is incompatible with its actual transport

Use the separate [one-retained-contact dispatch](../erk12-f11-five-eval-one-retained-contact-dispatch).
The scope is the same: any of the four exact real eleven-stage
heads, a nonzero common dilation, eight distinct individually live
raw clocks and weights, exactly one old evaluation clock among them,
any actual strict raw block, and the two fixed old-primitive
discrepancies with arbitrary actuators. This packet excludes
the previously remaining placement: the retained clock \(r\)
is one of the two bad old sites, strictly before a distinct
off-site final clock \(1\). Thus the two packets together
exclude the **single retained-contact all-live chart**, not
all nineteen-stage ERK tableaux.

Let \(t\) be the other bad old site, \(K_5\) the polynomial
of the five distinct old evaluation sites, \(N_7\) the monic
polynomial of the seven off-site raw clocks, and
\(N_8=(X-r)N_7\) the polynomial of all eight raw clocks.
Use \(b_s\) for an **old** output weight and \(\lambda_i\)
for the raw weights; \(\lambda_r\) is the weight at the physical
retained raw row. Their scalar quadrature at \(r\) has mass
\(W_r=b_r+\lambda_r\), but the original tableau has both
physical rows, which are not assumed identical.

## 1. The old scale and the actual own actuator

Under order twelve the dispatch proves \(\lambda B=\lambda T\),
and for \(\delta_1=\lambda TB-\lambda T^2/2\) the seven off-site
entries have nonzero affine cofactor \(p(X)=p_1(X-1)\).
Use its equations (1)–(6) and notation \(P_t,Q_t\):
\(P_t\in P_2\) is the full eight-raw pure-actuator polynomial
at \(t\); \(Q_t\in P_4\) interpolates \(pP_t/G\) on the seven
off-site raw nodes. It has the literal terminal root 1 and
\[
   Q_t\perp K_5P_2,\qquad
   Q_t\perp (K_5/(X-t))P_3 .
\]
Indeed \(P_t\) cannot be zero because the actual zero mark
would give \(p(t)=0\) while \(t\ne1\). Then \(Q_t\ne0\).
Therefore the marked scale polynomial
\[
     D_t^\#=\det(\int_0^1 (X-1)(K_5/(X-t)) X^{i+j})_{0\le i,j\le3}
\]
vanishes. The prior own-actuator argument shows that a
nonzero off-site numerator of \(U_r\) implies
\[
     D_K=\det(\int_0^1 K_5 X^{i+j})_{0\le i,j\le3}=0.
\]
This replay gives nonzero Sylvester resultant for the
degree-sixteen \(D_K\) and degree-twelve \(D_t^\#\) on
all four head branches and either choice of bad site.
Hence the off-site entries of the own actuator \(U_r\) vanish.

The exact separate pure moments at each old bad site are
\[
 b_s s^m=\sum_{i:\,c_i\ne r}\lambda_i c_i^m U_{i,s}
                         +\lambda_r r^m U_{r,s},
                          \qquad 0\le m\le5,\quad s=r,t .
\]
In particular \(\lambda_r U_{r,r}=b_r\).
The **original zero-mark** paired equation at the own site is
\[
  0=
     \sum_{i:\,c_i\ne r}\delta_{1,i}\ell_r(c_i)
                     +\delta_{1,r}(1+U_{r,r}),
  \qquad \ell_r=\frac{K_5}{(X-r)K_5'(r)} .
\]
The off-site sum is \(-p(r)/(K_5'(r)N_7(r))\) by
cardinal interpolation. Thus, putting
\(\omega_r=\delta_{1,r}/\lambda_r\),
\[
             W_r\omega_r=\frac{p(r)}{K_5'(r)N_7(r)}\ne0 .
                                                               \tag{1}
\]
This proves the relevant pooled weight is nonzero; it was
not assumed. No actuator or cofactor zero was divided away.

## 2. The same physical contact read is both zero and nonzero

The pure six moments at \(t\) use all eight original raw
coordinates, including \(r\). Since \(r\ne t\), at that
coordinate their interpolation gives
\[
  (r-t)\lambda_r N_8'(r)U_{r,t}=P_t(r),\qquad
                                      N_8'(r)=N_7(r)\ne0 .
\]
The original paired difference equation, **before** any
attempt to identify the two physical rows at \(r\), gave
\((r-t)\delta_{1,r}U_{r,t}=Q_t(r)/N_7(r)\).
Multiplying the latter by \(N_7(r)\) and using the former,
\[
                         P_t(r)\omega_r=Q_t(r).           \tag{2}
\]
This remains valid when either side vanishes; it uses no
division by \(P_t(r)\) or \(U_{r,t}\).

Now evaluate the exact integrated Bezout identity
\[
  \int_0^1 K_5(X)
    \frac{Q_t(Y)N_7(X)-Q_t(X)N_7(Y)}{X-Y}\,dX
                      =p(Y)P_t(Y)
\]
at \(Y=r\). Put \(I=\int_0^1(K_5/(X-r))N_7\) and
\(L=\int_0^1(K_5/(X-r))Q_t\). The true scalar cardinal rule
gives \(I=W_r K_5'(r)N_7(r)\ne0\) by (1).
Consequently
\[
   p(r)P_t(r)=Q_t(r)I-N_7(r)L,\qquad
   \omega_r=p(r)/I,\qquad
   P_t(r)\omega_r-Q_t(r)=-N_7(r)L/I.                     \tag{3}
\]
But \(L=0\) is impossible: together with \(Q_t\perp K_5P_2\)
it would give \(Q_t\perp (K_5/(X-r))P_3\) by division of
each test polynomial by \(X-r\) with constant remainder.
As \(Q_t=(X-1)q\) for nonzero \(q\in P_3\), both marked
scale determinants would then vanish. Their previously
checked nonzero resultant excludes it. This contradicts
(2), proving the claimed closure. Testing only the off-site
rational formula and dropping the retained pure equation
would miss exactly this obstruction.

For an additional rank check, the replay verifies that \(q(r)=0\)
would force two noncommon \(3\times3\) moment determinants
with weights \((X-r)(X-1)K_5/(X-t)\) and its product by \(X\).
This would also imply that an apparent solution of the
off-site marked gate has a one-dimensional polynomial kernel,
but that rank check is not needed in the contradiction.

## Replay

The arithmetic pins both prerequisite sources, checks exact
noncommon resultants (both fixed real algebraic head branches
and their radical signs), and independently checks the
undivided physical zero versus the Bezout residual.

    sha256sum -c MANIFEST.sha256
    python3 -B verify.py | cmp - verify.log

Use Python 3, SymPy, python-flint, and RK_RESEARCH_DIR
pointing at the public research directory if replaying
out of tree. This is a scoped written proof with outward
exact-arithmetic guards, not a Lean theorem or new global bound.
