# Seven zero weights and six distinct outgoing clocks without ordering

**Scope.** The [seven-zero, six-distinct-outgoing leaf](erk10-single-dirty-seven-zero-dense-live/README.md)
holds over **every characteristic-zero field**. The premises are an
actual strict fourteen-stage order-ten tableau, exactly seven zero
weights, $f_4=3$, $BF_4=0$, literal $d=d_2e_2\ne0$, multiclock $h$,
and six distinct clocks carrying $r=Ae_2$. This does not cover
seven-zero candidates with fewer outgoing labels, or establish a
general characteristic-zero order-ten floor of fifteen.

Keep the old notation $L_4=42X^4-84X^3+56X^2-14X+1$,
$\mathcal H=XL_4$, $t=c_3$, $p=c_4=c_5=2t$, $k=r/r_3$,
$Z=(A/t)(C/t-1)k$. Use the old literal ingress, including
$Z_5=-4/3$, the live relation $\mathcal H(c_i)=\eta Z_i$ away from
the terminal, and the rear contrast and square. These deductions are
polynomial, rank or strict-position arguments; the old signs occur
only in the gates replaced below. The actual right square has row
\[
       \omega=b\odot W(c)+hP_2(c),\qquad
       W=(1-X)^2(X-q)^2,\qquad \deg P_2\le2
\]
and is zero on old 9–14. Its true live label $q$ is at one of old
10/11. Its $hP_2$ term annihilates $E_5$.

## Fixed grids and the actual contact

For $\eta=0$, replace the five positive cardinal-square tests by the
nonsingular shifted $(1-X)$ Gram of size five: all five available
nonterminal labels must occur. The remaining root assignments in the
old proof are already an exact characteristic-zero exclusion.

If $\eta\ne0$ but $p=1$, the singular live labels are the Lobatto
grid, with the terminal label shared by old 5. The true rear $q$ is
an interior Lobatto root. If old 6 and 7 do not share a clock, the
old disjoint-window calculation still pays
$I(J[X^2(X-p)^2]W)=0$. At $p=1$ the cleared polynomial is
$25q^2-25q+7$, whose resultant with $L_4$ is **54289**. If 6/7
do share a clock $w$, old 7 is genuinely live and $w$ is interior.
The old $Z_7$ calculation would force $12w^2-30w+20=0$; its
resultant with $L_4$ is **5171616**. Thus neither singular gate
needs an ordered coefficient field.

It remains to take the regular chart, with true live clocks
$0,1,p,q$ and three remaining nonterminal labels. All are distinct,
and $\mathcal H$ is nonzero at the five nonzero nonterminal live
labels. If the original 6/7 contact occurs, the old [three-gate projection](erk10-single-dirty-seven-zero-dense-live/README.md#one-exact-projection-for-both-regular-cases)
and exact scalar exits already use only characteristic zero.

## Noncontact: three paid readings

Assume $c_7\ne c_6$. The true forward commutator gives $A_{76}=0$.
Write $f=X(X-t)(X-p)$ and interpret its numerical seed as cleared
at the physical ghost 2. Its actual $Af=0$ through 7 and
$A^2 f=0$ through 8. The real proof used only the last statement.
With $U=X^2(X-p)^2$, use instead the full
[same seam](ERK10-NONLOBATTO-UNORDERED.md#keep-the-actual-two-cuts):
\[
   H_{\rm mix}=12600 I(JU W)=0,\quad
   F=I(UW),\quad G=I(XUW)=g F,\quad g=c_8 .
\]
The last two pairings have grades $4+4$ and $5+4$ and overlap only
at old 8. In particular no clock multiplication of the grade-five
double advance is used. The exact [replay](erk10-seven-charzero.py)
shows that $H_{\rm mix}=F=G=0$ is impossible: the $q$-resultants of
$(F,G)$ and $(F,H_{\rm mix})$ are coprime over $\mathbb Q[p]$.
Thus $F\ne0$ and $g=G/F$. Old 6 and 7 are both rough ghosts at
distinct new nonzero labels: their true zero cubic advances would
otherwise force a live clock $0$ or $p$, or an already used rough
label.

### If old 8 is live: the old projection applies verbatim

In units of $t$, write $x=g/t$, let $s,v$ be the normalized rough
clock labels at 6,7, and let $m_s,m_v$ be their taps into old 8
under $M=A/t$. Write $f_0=X(X-1)(X-2)$. The zero double advance at 8
and the actual commutator give
\[
 \sum_{\xi=s,v}m_\xi f_0(\xi)=Jf_0(x),\qquad
 \sum_{\xi=s,v}m_\xi \xi f_0(\xi)=xJf_0(x).
\]
Both donors have $k_\xi=-\xi^2(\xi-2)$. At live 8 the true
quadratic and cubic reads give
$M_{83}=x^2-x^3/3+\sum_\xi m_\xi(\xi^2-2\xi)$.
Combining with $Mk=0$ there yields
\[
\begin{split}
 Z_8&=-x^2+x^3/3
      +\sum_\xi m_\xi[(\xi-2)k_\xi-(\xi^2-2\xi)]\\
    &=-x^2+x^3/3-(x-1)Jf_0(x)
      =-x^3(3x^2-15x+20)/12 .
\end{split}
\]
This is precisely the original contact trace with $g$ in place
of the earlier live $w$. The two other scalar gates of the old
projection also hold at $g$: the live hull gives the same moment
determinant, and
\[
 I(J[(X-g)f] W)=(G-gF-I(JU W))/4=0 .
\]
Hence the old degree-57 field ingress applies, including the
small-factor exclusions using $\mathcal H(p)\ne0$. At its actual
good place modulo 41 one has $t=6$, $p=12$, $q=21$, $g=30$.
The *additional* noncontact condition $H_{\rm mix}=0$ has residue
**13** there, a contradiction. This uses only the old scalar
field ingress, not its final rear gates or a read of $R(g)$.

### If old 8 is a ghost: one barycentric condition for both live cases

All six rough ghost labels are now $t,p,c_6,c_7,g,q$: one of
old 10/11 must be the last ghost, by the genuine mixed or dormant
event at $q$, and old 9,12,13 are live. Let
$S$ be the monic cubic of their true labels. Let $R$ be the
interpolated cubic response $k$ on the six rough labels. The
old genuine two $h k^2$ moments lower the interpolation degree
to three; $h_i k_i$ is barycentric on those six labels.
The actual $h$ is nonzero at old 12,13, and also at old 9:
otherwise $\omega_9=0$ would give $b_9 W(c_9)=0$, impossible
at a live label distinct from $q,1$.

Put
\[
 T(X)=JU(X)-\frac{JU(p)}{\mathcal H(p)}\mathcal H(X).
\]
The true column $4A^2 f$ has **live reads** $T$ at nonterminal
stages: its grade-five pure error on live sites is a common
multiple of $\mathcal H$, calibrated by the zero at live old 5.
The three paid $h C^j$ tests on $4A^2 f$ ($j=0,1,2$) show that its
$h$-weighted pools are a barycentric row (possibly zero) on the
four actual labels of $(X-q)S(X)$. This uses the physical zero
through 8; the two $q$ reads combine, and terminal $h_{14}=0$.

In both cases below this gives the same conclusion
\[
                  T(X)\equiv \alpha U(X)(X-g)\pmod S .       \tag{*}
\]

* **Nonzero live $hR$ row.** On the six nonterminal live labels
  the true $h_iR(c_i)$ equal $\mu_L/[X(X-p)(X-q)S]'(c_i)$
  with $\mu_L\ne0$. The regular hull is $D_L=X(X-p)(X-q)S$.
  Write $K=R+X^2(X-p)/t^3$. The actual rough contacts at $t,c_6,c_7$
  make these three roots of $K$, with $K(p)=-4$, so its leading
  coefficient $\gamma$ is nonzero and the rough hull is
  $D_G=(X-p)(X-q)(X-g)K/\gamma$. Use the
  [shared barycentric reconstruction](ERK10-NONLOBATTO-UNORDERED.md#barycentric-reconstruction-and-the-final-contradiction):
  $R$ is in the pencil $S,\ X(X-p)(X-g)$. At the three roots $x$
  of $S$, the two barycentric expressions for $h_iT(x)$ and
  $h_iR(x)$ show $T(x)/[x(x-p)R(x)]$ is the same scalar.
  Substituting the pencil yields (*).

* **Zero live $hR$ row.** The three nonzero actual $h$ reads at
  old 9,12,13 show that $R$ is a nonzero multiple of $S$.
  Every other live $h$ vanishes (a cubic cannot gain a fourth
  root). Since the six rough labels have nonzero $R$,
  the nine true $h$-active labels are distinct and $h$ is their
  barycentric row. For each root $x$ of $S$ it reads
  $h_i=\mu/[D_G(x)S'(x)]$ with $\mu\ne0$. Comparing again with
  the pools of $h_iT(x)$ gives $T(x)/(D_G(x)/(x-q))$ constant.
  The same rough hull formula gives
  $D_G(X)\equiv c(X-q)(X-g)U(X)\pmod S$ with $c\ne0$,
  since now $R\equiv0\bmod S$. This gives (*) in the zero-row
  case as well.

No condition on the order or sign of the clocks is used in (*).

## Exact last projection and rear tests

Both sides of (*) vanish at $X=0,p$. Therefore
\[
                  T=\alpha U(X)(X-g)+\beta X(X-p)S .
\]
Pair against $(1-X)(X-q)$ and $X(1-X)(X-q)$. The true live
degree-seven hull kills the second term after integration.
The $XL_4$ part of $T$ also disappears by the fixed anchored
orthogonality. Thus, setting
\[
 V_j=I[X^j(1-X)(X-q)JU],\qquad
 W_j=I[X^j(1-X)(X-q)U(XF-G)],\qquad j=0,1,
\]
we have $P_*=V_0W_1-V_1W_0=0$.

The replay eliminates $p$ between $H_{\rm mix}$ and $P_*$.
The resultant has two quadratic factors in $q$ (multiplicities
one and two) and one degree-12 factor. Over the first two
exact quadratic fields the gcd in $p$ is respectively $1$
and $p$, so neither can occur. The degree-12 factor is irreducible
modulo 29 and its linear subresultant in $p$ has unit slope over
$\mathbb Q(q)$; thus $p,g$ both lie in this degree-12 field.
The actual scalar quadrature determines the coefficients of $S$:
$S$ is monic cubic and
\[
                  I[X^{j+1}(1-X)(X-p)(X-q)S]=0,\quad j=0,1,2.
\]
At a simple place modulo 13 the recovered $q,p,g$ reduce to $2,10,9$.
The system has determinant **8** there and $S$ reduces to
$X^3-4X^2+6X+1$, irreducible modulo 13. Thus $S$ is irreducible
over $\mathbb Q(q)$, by the same good-place argument as before.

Now if row 11 is a ghost, the genuine rear contrast gives
$3z^2-4z(a_0+b_0)+6a_0b_0=0$ for $a_0=1-c_{13}$,
$b_0=1-c_{12}$, $z=1-q$. This is a quadratic with nonzero leading
coefficient in the third root of the reflected $S$, by its
elementary symmetric coefficients, impossible. This includes
the zero-live-$hR$ case, in which the live $q$ paired with a rough
ghost is necessarily dormant and must be old 10.

Otherwise 11 is the live $q$, and we are in the nonzero-live-$hR$
case. At $a=c_{13},b=c_{12}$ the true rows $bZ$ and $hR$ have
barycentric denominators differing only by the endpoint factor
$(X-1)/X$; with $\eta Z_i=\mathcal H(c_i)$ this gives
$\rho(x)\propto R(x)/L_4(x)$, just as in the ordinary contact
proof. The two rear readings therefore require
\[
              (1+q-2X)X(X-p)(X-g)/L_4(X)
\]
to take equal values at $a,b$. Its residue modulo the
irreducible cubic $S$ over $\mathbb Q(q)$ would be constant.
But at the same place modulo 13 the residue is
$-4X^2+6X+5$. All divisions in this computation are verified
units at that place. This eliminates the last noncontact case.

These are written reductions and exact rational/finite field
certificates. They do not reduce a hypothetical actual tableau
at a chosen prime, and do not assert any new Lean theorem.

## Consequence for the normalized four-through-eight-zero branch

The [at-most-five outgoing-label exit](erk10-single-dirty-balanced-four-marks/README.md)
also transfers to characteristic zero without changing its
chronology. Its only two ordered replacements are these:

* Once the true nonterminal live grid is contained in the five
  fixed Lobatto labels, the $(1-X)$ Hilbert Gram of size five
  factors through those five labels. Nonsingularity forces all
  five pooled weights to be nonzero. Positivity is not needed.
* At an opposing two-live $h$ pair, equal $h_i/b_i$ would make
  the ordinary weights oppose and pool to zero. Nonzero pooled
  weight therefore gives the needed unequal normalized reads.

The remaining four-mark recurrence and final complete 24-assignment
Lobatto product (172 modulo 227) are already characteristic-zero
algebra. For $4\le z\le7$, the support of $r$ is contained in the
$z-1$ ghosts other than 2. Thus this transferred exit and the
six-distinct result exhaust the normalized multiclock case there.
For $z=8$, the [eight-zero reduction](ERK10-NONLOBATTO-UNORDERED.md)
either excludes or gives a genuine seven-zero candidate in the
same class, now impossible. This excludes the normalized
$f_4=3,\ BF_4=0,\ d=d_2e_2\ne0$, multiclock-$h$ branch for
$4\le z\le8$ over characteristic-zero fields. No claim is made
about quartic rank four or the other order-ten branches.
