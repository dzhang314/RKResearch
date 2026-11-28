# Weighted-first DIRK11: a separable first-ghost cubic

**Result.** In the normalized no-local/no-early pointwise-zero
one-physical-dirty 13-stage DIRK11 chart with the fourth proper
reverse weight first live in \(V\) and live in \(G\), the exact
first-ghost cubic \(F=C(B+X-1)-(X-1)B^2\) has three distinct
roots over an algebraic closure of every characteristic-zero
coefficient field. A Möbius form has provably live leader and
permits a homogeneous monic extension without inversions of
any variable coefficient. No generic existence or nonexistence
is asserted: unrestricted real DIRK11 remains 13–14.
The final section records the independent pre-ghost cutoff,
**not** a pre-ghost closure.

## 1. Scale-independent cubic and its exact Möbius form

Use the
[weighted-first ingress](../dirk11-thirteen-invisible-pointwise-zero-z1-live-G-fourth/README.md)
in fourth gauge \(X=(1-c)/z\) and its
[scale-aware lost-leader result](../dirk11-thirteen-invisible-weighted-first-lost-leader/README.md).
Here \(G=G_{\rm raw}/\alpha,\ P=P_{\rm raw}/\alpha\);
the raw cubic leader \(\alpha\) is not assigned a value.
The weighted-first primitive relationships are invariant in
this common scale. Write \(P=X(X^2+pX+u)\),
\(u=p^2/(p+6)\), \(B=\ell X-\mu\),
\(\lambda=1/4-\ell\), and let \(S=X^3+s_2X^2+s_1X+s_0\)
be the old proper cubic. The actual quantities
\(p,p+6,2p+3,\mu,\lambda,B(1)\) are nonzero
(\(\mu u=\lambda s_0\)). Put \(d_0=10(2p+3)\).
The true second fit is
\[
 d_0 C=((8p+6)X-2p)B-pX(X-1).
\]
The normal first-later-ghost equation is the full \(F\)
given above. Its cubic coefficient is already known
nonzero by the lost-leader exclusion.

When a ghost \(r\) physically follows \(b=1\), the true
identities are \(C(r)=d_r B(r)=(r-1)t_r\) and
\(B(r)=t_r+d_r\), for its fourth tap \(t_r\) and
literal diagonal \(d_r\). Here \(r\ne1,B(r),d_r\ne0\)
as proved in the scale-aware packet; also
\(K_0(r)\ne0\) since a zero fourth tap would force
\(C(r)=0\) and \(d_r=B(r)\ne0\).
Thus the actual fractional coordinate
\[
 t=(r-1)/B(r),\qquad
 r=(1-\mu t)/(1-\ell t)
\]
is valid. The second denominator is
\(1-\ell t=B(1)/B(r)\), not a genericity assumption.
The exact binary-form identity is
\[
 (1-\ell t)^3\,d_0\,F\bigl((1-\mu t)/(1-\ell t)\bigr)
    =B(1)^2\,\mathcal G(t).
\]
The right-hand cubic has ascending coefficients
\[
 \begin{aligned}
 g_0&=6(p+1),\\
 g_1&=5p+6-(18p+30)\ell+(12p+24)\mu,\\
 g_2&=2p\ell-(7p+6)\mu-p,\\
 g_3&=p\mu.
 \end{aligned}
\]
Its leader is actually live, even without the original
lost-\(F\) proof. The exact pole checks are
\[
 \mathcal G(-1)=d_0 B(1),\qquad
 g_3+\ell g_2+\ell^2g_1+\ell^3g_0
      =d_0 B(1)[X^3]F .
\]
Thus no root at the inverse pole can be silently dropped
when \(F\) is genuine cubic (and if \(\ell=0\) there
is no pole there). The known \(C(1)\ne0\) case
also gives \(p+1\ne0\).

With \(L_*=p^2(s_2-p)-(p+6)s_0\), use the live
\(H=12L_*\) and the exact
\[
 H\ell=3L_*-p^3,\qquad H\mu=p(p+6)s_0.
\]
The coefficients \(c_i=H g_i\) of \(H\mathcal G\)
are therefore polynomial in the ordinary parameters.
Its leading \(c_3=p^2(p+6)s_0\) is live. To adjoin a
candidate transformed root use the full monic cubic
for \(y=c_3 t\):
\[
          y^3+c_2 y^2+(c_1c_3)y+c_0 c_3^2=0 .
\]
This extension is monic even at a spurious formal
parameter with \(c_3=0\); the definition requires
no variable coefficient inverse. At a true parameter,
\(c_3\ne0\) and it retains every candidate root.

## 2. Exact inverse-free discriminant projection and exclusion

The separately checked symbolic identity is
\[
       \operatorname{disc}(d_0 F)
       =B(1)^2\operatorname{disc}(\mathcal G).
\]
Thus testing the discriminant of \(H\mathcal G\)
is equivalent to testing that of the actual \(F\),
since \(B(1),H,d_0\) are live. It also deflates those
guaranteed-live scale factors beforehand, not by
discarding a factor seen only in a residue.
Take the explicit cubic discriminant in the polynomial
\(c_i\), and its absolute multiplication norm in the
ordinary \(a\)-quartic and weighted-first \(p\)-cubic
of total rank 12 over \(\mathbb Q(z)\).
The only inverse in this projection is the ordinary
quartic leader \(132z^5 J_4(z)\), already live.
The reduced norm has degree pair 368/536:
the denominator is proportional to \(z^{248}J_4(z)^{72}\)
and the numerator is proportional to the eighteenth
power of the forbidden ordinary endpoint-contact
quartic, times irreducible factors \(D_{16},D_{280}\).
The endpoint-contact quartic is the factor in
\(J_5(z)+J_4(z)=2z(66z^4-144z^3+108z^2-32z+3)\),
which would put the actual ordinary endpoint among
the five distinct proper roots. The remaining exact
coefficient list **physical.txt** has degree 296.

Use the same rank-safe cofactor kernel as in the prior
[lost-leader proof](../dirk11-thirteen-invisible-weighted-first-lost-leader/README.md#3-exact-d16-and-d60-projection-and-rank-safe-recovery),
but put the *transformed discriminant* in place of the
lost-leading equation. First take its determinant in
the monic \(p\)-cubic, then use the first three rows of
its multiplication matrix in the monic \(a\)-quartic
to obtain the actual \(a\). The first two rows in the
specialized \(p\)-cubic give actual \(p\). Their first
coordinate cofactors are units at the respective full
finite-field place. At any true evaluation the vectors
\((1,a,a^2,a^3)\), then \((1,p,p^2)\), annihilate
the corresponding rows; the checked cofactor gives a
unique exact possible parameter. No old root ordering
or embedding selection is used.

* **D16:** At the good place \(107,\ z+98\), both
  recoveries are live. The exact reference
  \(a=-4-H_{z,3}/H_{z,4}\) lies in the exact ordinary
  quartic, by rational polynomial remainder on the
  degree-16 field. At that reference \(s_2=-4\),
  and \(p=-6\) is an exact solution of the old
  weighted-first cubic. In the transformed
  discriminant circuit its \(c_3,c_2\) are both
  zero, so it is an actual reference solution of
  the necessary polynomial discriminant system.
  This proves, by cofactor uniqueness, that the
  true pair would use \(p=-6\), a contradiction.
  The equality is not asserted from the finite
  residue alone.
* **D280:** At \(103,\ z^2+26z+29\), the same
  cofactor recoveries are live. Apply all three
  [actual chronology constructions](../dirk11-thirteen-invisible-pointwise-zero-z1-live-G-finite-clock/README.md#2-the-three-actual-branch-towers-over-qz)
  in full monic bases. If one or two ghosts follow
  \(b\) before \(a\), keep the entire first-ghost
  cubic, whether or not the residue algebra is
  reduced, and then the entire first continuation
  quadratic. The other necessary quadratic is a
  unit in both rank-six towers. If \(a\) comes
  first, the actual adjacent-fifth quadratic and
  following ghost quartic give a rank-eight
  tower in which the final quintic is a unit.
  The arithmetic checks all successive inverse
  operands and leaders, with no trimming on
  residue rank loss. Nonzero multiplication
  determinants in these same monic algebras
  prove the original characteristic-zero units
  and exclude every actual evaluation.

It follows that \(F\) is separable. These checks do not
require a real place, positivity, or reduction of actual
tableau coefficients modulo a prime. The modular arithmetic
is only a good-reduction certificate for exact clock-field
units and the two exact linear recoveries.

## 3. Rollback-independent pre-ghost restriction

The following is a separate actual restriction, with no
absolute first-clock value imposed on the monic cubic.
Use the
[no-early ingress](../dirk11-thirteen-invisible-pointwise-zero-z1-no-early-ingress/README.md)
and suppose the \(h\)-only ghosts begin before the fourth
proper weight. Through the three old proper weights \(V=0\);
their ratios for the chosen \(G\) are \(P(j)\), all live.
The true error
\(NW(R)-W(IR)=K_0(X)G,\ R=XS\) has \(\deg K_0\le2\)
and \(K_0(j)=-IR(j)/P(j)\) at every old clock.
If it were identically zero, \(IR\) would have four distinct
double roots: the three old proper clocks and the actual
reverse origin 0. Indeed its derivative is \(R\), zero
at all four, and its value at 0 is zero by anchoring.
This contradicts the genuine nonzero degree-five primitive.
At every actual pre-fourth ghost all earlier weighted
\(R\) donors are zero (including the terminal at \(X=0\)),
so \(K_0\) vanishes at each of these live, distinct ghost
clocks. Therefore there are at most two.
For exactly two the first \(q\) has zero diagonal and
commuting derivatives, giving \(B(q)=C(q)=0\); the second
\(r\ne q\) has
\(C(r)=d_rB(r)=(r-q)(B(r)-d_r)\) and
\(B(r)=\ell(r-q)\ne0\). Thus \((1+\ell)d_r=B(r)\)
and both factors are live. This proves only the cutoff
and true pivot, not exclusion of the one- or two-ghost
cases. The correct raw first paid value is
\(6\alpha P(j)=j^3\) throughout.

Run **python3 symbolic.py**, **python3 project.py** and
**python3 check.py** with SymPy and python-flint.
The exact normalized clock list is recorded in
**physical.txt**, and the pinned residue results in
**exact.txt**. The Lean companion kernel-checks
the homogeneous Möbius, pole and monic-root identities
over commutative rings. The exact polynomial norm,
finite-field lifting and rooted-stage ingress are
the separate mathematics above.
