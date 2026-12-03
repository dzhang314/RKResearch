# Minimum 21 for the restored pure-vertical proper pair, with arbitrary weights

Use the real **eight-old** restored three-copy fold of the
[published all-live theorem](../dirk14-three-copy-live-vertical-minimum/README.md):
the degree-five decoder, exact old copy evaluations and primitives at
\(1,a,b\), old size-six line restored by \(N\sigma=B^2\), true \(U=BP_3\)
with \(B=(X-1)(X-a)(X-b)\), and no weight on the other old rows.
Require that the new labels be disjoint from the three old copies,
and that there be exactly one repeated pair, at a proper label.
In the twelve-new order-fourteen branch suppose the actual
\(G=D_2\) is **pure vertical**, supported on the two physical
positions of that pair with opposite nonzero entries.
**No individual new weight is assumed nonzero.**

No such twelve-new block attains order fourteen. At most eleven
new rows are already excluded by the
[original rank/stall theorem](../dirk14-three-copy-forced-rank-four-flags/README.md),
without assuming \(G\) localized there. The
[actual width-21 restored method](../dirk14-twenty-one-restored/README.md)
attains the resulting architecture-specific bound with a pure vertical pair.
Diffuse \(G\), additional repeats, old/new overlaps, and a different
old decoder or restore are outside this claim. The unrestricted real
DIRK14 interval is unchanged.

## The first physical copy is live, and no invisible early row can wait

In twelve new slots the original rank theorem gives \(D_0=D_1=0\)
and the true grades \(8,9,10,11,12\) of \(Z_m\) for \(m=8,\ldots,12\).
The quadrature of \(XB^2\), zero at all old weighted rows and
at new zero clocks, has strictly positive integral on \([0,1]\).
Thus a live proper weight exists. If \(w_i\) is the first live weight
in reverse chronology, \(D_{0,i}=D_{1,i}=0\) force its clock to be zero:
its diagonal equals \(X_i\) and satisfies \(X_i^2=X_i^2/2\).
At the first live proper row \(i_*\), all earlier \(wX\) and \(wX^2\)
entries are zero, so \(M_{i_*i_*}=X_{i_*}/2\) and
\(G_{i_*}=w_{i_*}X_{i_*}^3/6\ne0\). Here \(M=N^T\) in reverse chronology.
Every earlier \(G\) entry vanishes, even at an erased proper row:
both available \(wX^2\) and the current correction \(wX^3/3\) vanish.
Therefore \(i_*\) is the **first physical copy** of the supported pair,
and \(w_{i_*}\ne0\). The origin weight is also live.

Write \(W_8=Z_8^\perp\). The following eleven-coordinate map is an
isomorphism, regardless of how many weights vanish:
\[
      P_6\oplus W_8\longrightarrow\mathbb R^{11},\qquad
      (p,f)\longmapsto (wp-f)_{\rm pre},
\]
where “pre” means all but the last physical reverse row. Indeed,
let \(z_*\) be that last clock and \(C_*=(X-z_*)B\).
If \(wp-f\) is supported at the last row, test it on \(C_* P_3\),
and test \(M(wp-f)\) on \(C_*P_2\). Lower triangularity keeps both
vectors supported there. From
[the actual grade-eight equality](../dirk14-three-copy-actual-grade-eight-rank/README.md)
we have \(W_8\perp BP_4\) and \(MW_8\perp U\).
The original \(D_j\perp U\) for \(0\le j\le 6\) and scalar exactness
through degree thirteen now give
\(\int_0^1 p C_*P_3=\int_0^1 (Jp)C_*P_2=0\),
where \(Jp(X)=\int_0^X p\). No weight is inverted.
Integration by parts in the second test uses primitives of \(C_*s\)
based at \(1\), with \(s\in P_2\). Their remainders modulo \(C_*\)
fill \((X-1)P_2\): if the remainder is zero, Rolle at the four
distinct real roots of \(C_*\) forces three intervening roots
of \(s\), so \(s=0\). The primitive quotient belongs to \(P_3\).
Consequently
\[
 \int_0^1 p(X)(1-X)P_6(X)=0,\qquad
 P_6=P_2+(X-a)(X-b)(X-z_*)P_3 .
\]
Taking the second factor \(p\) yields \(p=0\) by positivity.
Then \(f=0\) because a vector supported at the last row cannot
annihilate \(B\) unless it is zero, and \(B(z_*)\ne0\).
The dimensions are \(7+4=11\).

By the [forced vertical flag](../dirk14-three-copy-forced-vertical-quadratic/README.md),
\(H=MG-(X_{i_*}/2)G\) and \(W_8=\langle G\rangle+HP_2\).
An erased preanchor row outside the pair must therefore have
nonzero actual \(H\); if its \(H\) vanished, the entire image of
the displayed isomorphism would vanish on that coordinate.
But \(H=0\) through the first physical copy by causality and the
trapezoid diagonal. This removes every erased row before that
copy, so the literal first two reverse positions are the live
origin and the live first proper copy. The first four exterior proper
labels, if reached, are all preanchor: there are \(12-1-2=9\)
exterior proper positions.

## Nine true raw laws and an erased second copy

Scale by \(x_*=X_{i_*}\ne0\) and use \(Y=X/x_*\),
\(A=M/x_*\), \(G/x_*^3,H/x_*^4\) (again written \(G,H\)).
The forced flag gives, in raw coordinates,
\[
 \begin{split}
 A(wf)&=wJf+G\mathcal S(f)+H\mathcal T(f)(Y) \qquad(f\in P_5),\\
 AG&=G/2+H,\qquad AH=HQ(Y),\qquad A(YH)=HR(Y),\\
 \mathcal S(f)&=[Y^2]f+\tfrac32[Y^3]f+\tfrac95[Y^4]f+2[Y^5]f,\\
 \mathcal T(f)&=\lambda[Y^3]f+P[Y^4]f+C[Y^5]f ,
 \end{split}
\]
where \(P,Q\in P_1\), \(C,R\in P_2\), and \(J\) now integrates
in \(Y\). Multiplications by clock functions are coordinatewise.
First copy: \(Y=1,\ G=w/6,\ H=0\).

If the second copy is erased, we can use the two-coordinate
change \(T=\left(\begin{smallmatrix}1-t&0\\ t&1\end{smallmatrix}\right)\)
on the pair in its actual chronological order, identity elsewhere,
with \(t=1/2\). It commutes with clock multiplications, has
column sums one, and is invertible and lower triangular. Thus
\(A'=TAT^{-1},(w',G',H')=T(w,G,H)\) satisfy the **same nine raw laws**
and causality. The first copy is still live and its ratio is still
\(G'_1/w'_1=1/6\); the second now has a live weight. Both vertical
entries are multiplied by \(1-t\) and \(H'=H\) since \(H_1=0\).
The numerical scalar weight pool is preserved. Exterior rows keep
their weights and height values wherever normalized.
This transports only the displayed identities, not an all-tree
order or fold. In what follows replace the pair this way if
necessary, without altering any erased exterior. In particular,
after division **only at live rows**, write \(g=G/w,\ h=H/w\).
The difference \(\delta=g_{\rm second}-1/6\) vanishes exactly
when the pair scalar pool vanishes.

For an erased exterior receiver at \(y\), \(G_i=0\) but \(H_i\ne0\).
Two rules will be used without division by an erased weight:

1. If a scalar polynomial \(f\) of degree at most five vanishes at
   the preceding distinct live labels, then its actual input
   \(wf\) is zero on every donor of this row, including self.
   Hence \(\mathcal T(f)(y)=0\).
2. If the marked input \(G\) equals \(wf\) on all available rows,
   \(AG_i=H_i\) implies \(\mathcal T(f)(y)=1\). Such an equality
   must include self, where both coordinates in this rule vanish.

## First erased exterior tests

Let \(r,u,z\) be the first three exterior proper labels.

* An immediate return with nonzero pool is impossible
  (the original \(Y,Y^2\) inputs on \(0,1\) agree).
  A zero-pool return here is flat: apply the actual \(g\) equation
  to its degree-one scalar representative and compare the two
  copies, as in the
  [flat return proof](../dirk14-three-copy-vertical-zero-pool-all-timing-cap/README.md).
  Before \(r\) there is therefore either one copy or a flat
  zero-pooled pair. An erased \(r\) would give \(\mathcal T(Y/6)=1\),
  impossible. The live \(r\) fixes \(h_r=r^3/[36(r-1)]\ne0\)
  and \(\lambda=3(r-1)(r-2)\) by the earlier original row.
* A zero-pool return with exactly one exterior is flat by the
  same degree-two comparison, independent of the yet uncreated
  \(u\). An erased \(u\) before return or after a flat return
  would give \(\mathcal T(Y(Y-r)/(6(1-r)))=1\), impossible.
  After a **nonflat** return with one preceding exterior,
  the [original one-between return calibration](../dirk14-three-copy-vertical-quadratic-one-between-cap/README.md)
  forces \(r\ne2\), hence \(\lambda\ne0\). But an erased \(u\)
  would then give \(\mathcal T(Y(Y-1)(Y-r))=\lambda=0\).
  Thus \(r,u\) are always live.
* Before return, or after one that is flat, the earlier pure
  \(u\)-equation gives \(r\ne2u\) by the unpadded scalar pivot.
  A zero-pool return at this point is also flat by the
  degree-three comparison from the same published proof.
  An erased fresh \(z\) without a nonflat return would require
  \[
       \mathcal T\!\left(\frac{Y(Y-r)(Y-u)}{6(1-r)(1-u)}\right)
       =\frac{\lambda}{6(1-r)(1-u)}=1 .
  \]
  This forces \(r=2u\), impossible. The live \(z\) is then subject
  to the already verified actual third-exterior relations,
  including their scalar polar.

## First erased exterior after a nonflat return

The only remaining early configurations to test for erased \(z\)
are \(0,1,r,1,u,z\) and \(0,1,r,u,1,z\).
Here \(r,u\) and both copies now have live weights, so the true
local ratios at the earlier positions are exactly the calibrated
ones in the published proofs. If \(z\) is live, the
[one-between cap including its erratum](../dirk14-three-copy-vertical-quadratic-one-between-erratum/README.md)
or the [after-two cap](../dirk14-three-copy-vertical-after-two-cap/README.md)
already forbids it with all scalar poles checked.

For erased \(z\), both \(F_4=Y(Y-1)(Y-r)(Y-u)\) and \(YF_4\)
are literal zero inputs after multiplication by \(w\).
Rule 1 applied to these two scalar tests gives the unpadded necessary reads
\[
      P(y)=\lambda e_1,\qquad C(y)=\lambda(e_1^2-e_2),
      \qquad e_1=1+r+u,\quad e_2=r+u+ru .
\]
No value of the unseen self or its erased stage profile was set to zero.

* **One-between.** The genuine affine \(P\) has slope
  \(18(r-1)^3/[5(2r-1)]\ne0\) by the already guarded \(r\).
  For the scalar-regular \(u=-r(r+1)/A_r\), put
  \(A_r=r^2-4r+1,\ K_r=5r^2-14r+5,\ U_r=r^2-3r+1\).
  The first read gives
  \(y=-r(r+1)(3r^2-7r+3)/[2(r-1)^2 A_r]\).
  At this \(y\), the second read has exact debt
  \[
     \frac{3r^2(r-2)(r+1)^2U_r^2}{2(r-1)A_r^2K_r}.
  \]
  All factors other than \(U_r\) already have strict guards from
  the original fourth/fifth rows, and \(U_r=0\) makes the earlier
  scalar \(u\)-pivot zero. In the actual \(u\)-polar branch
  \(U_r=0,\ u=r+1\), the first affine read forces \(y=u\) in
  the whole quadratic field, hence for both real embeddings.
* **After-two.** Put \(s=u/r\), \(B_s=s^2-4s+1\),
  \(K_s=5s^2-14s+5\), \(U_s=s^2-3s+1\).
  The previously guarded factors
  \(s,s-1,s+1,2s-1,s-2,B_s,K_s\) exclude the denominator
  and slope exceptions for the canceled \(P,C\), also at the older
  return polar: the slope of \(P\) is
  \(-18(s-1)^3(2s-1)B_s/[5s^2(s-2)(s+1)^2]\).
  The first read gives
  \(y=(3s^2-7s+3)/[2(s-1)^2]\).
  The exact second debt is
  \[
      -\frac{3(2s-1)^2B_s U_s^2}{2s^2(s-1)(s+1)^2K_s}.
  \]
  Thus \(U_s=0\), but then \(y=1\), the existing pair label.

In both cases the erased receiver is impossible as a separated row.
The new replay also rechecks a rational five-row prefix with
a truly erased second copy obtained by the inverse pair change.
It still has a nonzero pair pool and satisfies all 45 raw comparisons.
This is a local prefix, not a scalar or full tableau attachment.

## Delayed return and fourth exterior, with erased rows included

Before any return after three exterior labels, \(r,u,z\) are live by
the checks above. The [original after-three determinant](../dirk14-three-copy-vertical-after-three-cap/README.md)
is on the two unchanged same-clock tests, so it excludes
a nonzero-pool return there, including one made live by the pair
change. The parallel zero-pool comparison forces its return flat.
A still later return must wait for a fourth exterior.
For a zero-pool pair every earlier admissible return is flat;
this also exhausts its possible delays up to the fourth exterior.

For a fourth exterior, before return or after a flat return, put
\(F=Y(Y-r)(Y-u)(Y-z)\), \(c_0=1/(6F(1))\), and let \(p\in P_3\)
interpolate the earlier genuine \(h\) at \(0,r,u,z\).
The [published mixed factor](../dirk14-three-copy-vertical-zero-pool-all-timing-cap/README.md)
uses
\[
  N_0=-J^2F,\quad W=Y\mathcal T(F)-\mathcal T(YF)-(Y-1)/c_0,\qquad
  V=\mathcal T(Yp)-Y\mathcal T(p)+6(Y-1)p(1)+YQ-R .
\]
For a live fourth exterior its original action implies
\(N_0=hW,\ J^2p=hV\) there.
For an erased fourth exterior, \(G=c_0 wF\) on all available
physical rows, including its own, so rule 2 gives
\(\mathcal T(F)=1/c_0\) at the receiver. Rule 1 applied to
\((Y-1)F\) gives \(\mathcal T(YF)=1/c_0\), whence \(W=0\).
On the preceding original donors,
\(H+6p(1)G=wp\) and \(YH+6p(1)G=wYp\).
At the erased receiver their current differences from those scalar
inputs are \(H_i\) and \(yH_i\). In the second genuine action
minus \(y\) times the first, the self terms cancel. Divide only
by \(H_i\ne0\) to get \(V=0\).

In either case \(N_0V-(J^2p)W=0\) is necessary, but the exact
factor is
\[
 -\frac{Y^2F\{ru(r+u)+(r^2-4ru+u^2)Y\}^2}
        {60(r-2u)(2r-u)(5r^2-14ru+5u^2)} .
\]
Its denominator was guarded by the actual live \(r,u,z\), including
the original \(z\)-polar. The squared linear factor vanishes only
at \(z\), already an earlier exterior. Thus no fourth exterior is
possible in these timings, whether its weight is live or erased.
Together with the immediate, one-between, and two-between cases,
this exhausts all placements in twelve physical new slots.
In every case the obstructed row is required before the last-slot
exception to preanchor visibility.

## Replay

The executable verifies the exact public dependency bytes, one
literal erased-return fixture, and both new erased receiver
identities with their earlier denominator/polar guards.
The analytic rank and chronological arguments above do not
depend on the five-row example.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
