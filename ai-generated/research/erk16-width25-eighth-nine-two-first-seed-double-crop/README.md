# Removing both first-seed finishing partners: a two-read strict repair

Assume an original strictly explicit width-25 tableau of
ordinary rooted order sixteen over a field with \(16!\ne0\).
Use grades equal to rooted size minus one. Assume \(f_8=9\)
and exactly four original nonzero first-seed sites on two
numerical reflected clocks \(a,z\).
Use \(c=A\mathbf1,\ y=1-c,\ N=A^{\mathsf T}\) and \(s=Nb-yb\).
As in the [two-label census](../erk16-width25-eighth-nine-two-first-seed-labels-physical-census/README.md),
write \(s=s_a+s_z\), choose \(a\) to be the first pair
to finish, and use the actual rows
\[
                Ns_a=h,\qquad Ns_z=-h+\kappa s_a .
\]
Here \(h\ne0\) is supported strictly before both pair-finishing
sites, and \(E_{13}^{\perp}=K s_a+K s_z\),
\(E_{12}^{\perp}=K s_a+K s_z+K h\).
No literal-terminal assumption is made.

Let \(i_a<i_z\) be the pair finishers and
\(\lambda_m=b_{i_m}/s_{i_m}\) for \(m=a,z\), without
assuming \(\lambda_a\ne0\). The
[later-pair deletion test](../erk16-width25-eighth-nine-two-first-seed-pairs-repair/README.md#1-the-exact-strict-crop-and-its-two-top-residuals)
earns \(\lambda_z\ne0\). Define
\[
                \delta=\lambda_a-\lambda_z,\qquad
                \eta=a\lambda_a-z\lambda_z .
\]
Delete both finishers, copying the corresponding earlier same-clock
mates by reconstruction \(R\). With \(\Pi\) the restriction, the
strict width-23 tableau is \(B=\Pi A R,\ \beta=R^{\mathsf T}b\).
Thus \(\beta\) uses the two actual ordinary pair sums, not separately
shifted weights. This tableau has ordinary order at least fourteen.
A vector \(u\) supported strictly after the last nonzero site of
\(h\) in the retained physical order would give a strict order-sixteen
tableau \(B+u h^{\mathsf T},\beta\) if
\[
                         \beta^{\mathsf T}u=\delta,\qquad
                    (Y\beta)^{\mathsf T}u=\eta.                 \tag{1}
\]
In particular there cannot be two distinct live labels of \(\beta\)
strictly after the last \(h\)-support. If the suffix of \(\beta\)
is live at just one numerical label \(v\), then \(\eta\ne v\delta\).
These are necessary restrictions, not an unconditional four-site
exclusion.

## 1. One exact defect of the strict reconstruction

The two coordinates removed are later than their own mates, so
\(\Pi A R\) is strict. The reconstruction sends constants to
constants and commutes with the respective clock marks, so the
retained clocks are unchanged. Write
\[
      \ell\coloneqq e_{i_a}/s_{i_a}-e_{i_z}/s_{i_z}.
\]
In formulas on the retained stages, \(h\) is its retained
restriction; \(R^{\mathsf T}h\) is that very same row because
neither deleted coordinate meets its support. For any original
column \(v\),
\[
    v-R\Pi v
       =e_{i_a}\frac{s_a^{\mathsf T}v}{s_{i_a}}
        +e_{i_z}\frac{s_z^{\mathsf T}v}{s_{i_z}} .
\]
Apply this to \(A R v\), using \(s_a^{\mathsf T}R=s_z^{\mathsf T}R=0\)
and the two actual transpose identities. This gives the exact
operator identity
\[
                          A R=R B+\ell h^{\mathsf T}.          \tag{2}
\]
Moreover,
\[
 b^{\mathsf T}\ell=\delta,\qquad b^{\mathsf T}Y\ell=\eta,\qquad
 b^{\mathsf T}A\ell=(Yb+s)^{\mathsf T}\ell=\eta ,
\]
where \(s^{\mathsf T}\ell=1-1=0\). If \(N_*=B^{\mathsf T}\), the
ordinary first and quadratic reverse seeds of this *uncorrected*
tableau are
\[
                   N_*\beta-Y\beta=-\delta h,\qquad
               2N_*(Y\beta)-Y^2\beta=-2\eta h .                \tag{3}
\]
Indeed (2) transposes to
\(N_*R^{\mathsf T}v=R^{\mathsf T}Nv-h(\ell^{\mathsf T}v)\).
The original first and quadratic seeds lie in
\(K s_a+K s_z=\ker R^{\mathsf T}\).

## 2. The exact output comparison in grades fourteen and fifteen

Since \(h\) kills \(E_{12}\), (2) and the coordinatewise-product
property of \(R\) show by induction that all rooted stage vectors
through size fourteen are exact lifted vectors of \(B\).
For size fifteen the original vector is still the exact lift
unless the root is unary. If it is unary with size-fourteen
child \(\phi\), the original stage vector is its uncorrected
lift plus \(\ell\, h^{\mathsf T}\phi\); here and below \(\phi\)
may be written in its retained coordinates. Thus the only
possible size-fifteen output difference, original minus
uncorrected, is \(\delta h^{\mathsf T}\phi\).

At size sixteen, a nonunary root can have a child of size
fourteen only together with a leaf. All other nonunary
branches are exact by (2) and \(h|_{E_{12}}=0\).
The leaf-plus-child shape gives difference
\((\delta-\eta)h^{\mathsf T}\phi\), since the leaf multiplies the
large unary factor by \(C=I-Y\), and \(CR=R C_*\).
For a unary root with size-fifteen child, let \(v_*\) be that
child's uncorrected vector. By (2) the difference is
\(\delta h^{\mathsf T}v_*\), plus
\(\eta h^{\mathsf T}\phi\) in the double-unary case. The latter
comes from applying \(A\) to the child's leakage \(\ell h^{\mathsf T}\phi\).
This accounts for all top-order changes.

## 3. A strict two-read repair and its late support obstruction

For \(u\) as stipulated, \(u h^{\mathsf T}\) is strictly lower
triangular, \(h^{\mathsf T}u=0\), and the clocks are unchanged
since \(h^{\mathsf T}\mathbf1=0\). Applied to \(B\), it changes
no rooted profile through size fourteen. In the comparisons of
Section 2, the repaired outputs minus the uncorrected outputs
are exactly the same formulas with \(\beta^{\mathsf T}u\)
instead of \(\delta\) and \((Y\beta)^{\mathsf T}u\) instead of
\(\eta\). For the double-unary correction use
\(\beta^{\mathsf T}B u=(Y\beta)^{\mathsf T}u\) by (3) and
\(h^{\mathsf T}u=0\); the quadratic update also vanishes by
that latter equality. This proves sufficiency of (1) from
the actual original order-sixteen equations. Conversely
within this family, the size-fifteen unary output and
size-sixteen leaf-plus-child output at any size-fourteen
\(\phi\) with \(h^{\mathsf T}\phi\ne0\) force the two reads.
Such a child exists because \(h\notin E_{13}^{\perp}\) but
\(h\in E_{12}^{\perp}\).

Any successful repair would contradict the
[all-ring order-sixteen stage floor](../erk16-arbitrary-ring-floor25/README.md).
If two suffix sites have nonzero \(\beta\)-weights and
distinct reflected clocks, their two columns in (1) are
independent. If the suffix has exactly one live clock \(v\),
its image in (1) is the line \((r,vr)\), so it cannot contain
\((\delta,\eta)\). These arguments use no unverified
division by \(\lambda_a\). In particular \(\delta,\eta\)
cannot both vanish because \(\lambda_z\ne0\) and \(a\ne z\).
The uncorrected crop is exactly order fourteen when
\(\delta\ne0\), and exactly order fifteen when \(\delta=0\);
neither case silently imports order sixteen on the crop.
