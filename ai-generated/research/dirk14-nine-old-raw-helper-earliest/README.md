# Earliest genuine zero-weight helper in the raw distinct 9+11 fold

We keep the degree-five three-copy old fold and actual grade
hypotheses of the [chronological cap](../dirk14-nine-old-chronological-projection-cap/README.md).
All eleven late clocks are distinct and disjoint from the old
copy clocks. Exactly one late mass is zero. This is a scoped
obstruction to an ineffective helper at any placement and to
the earliest possible effective helper, not an unrestricted
method or stage-count exclusion.

Write \(A=N^\top\) on **raw covectors** in reverse chronology,
\(b=b_{\rm late}\), and \(H=D_2\). From the last-slot cap,
\(\dim W_8\le4\) regardless of zero masses. The same cardinal
annihilator formula on eleven distinct unshared sites forces
\(D_0=D_1=0\): a nonzero defect would give respectively six
or five independent clock pads in \(W_8\). At least one
\(b_iX_i\ne0\) since ten masses are live on distinct sites.
Thus \(D_2\ne0\): otherwise the exact weighted \(X,X^2\)
reads at the first nonzero \(bX\) would force its diagonal
both \(X/2\) and \(X/3\).

The four clock pads of \(H\) exhaust \(W_8\); its cardinal
numerator has degree at most two and hence at least nine
entries of \(H\) are nonzero. Polynomial comparison on
those entries after padding gives the actual raw laws
\[
\begin{aligned}
 A(bp)&=bJp+H T(p) &&(p\in P_5),\\
 T(1)&=T(X)=0,\quad T(X^2)=1,\quad \deg T(X^j)\le j-2,\\
 A(X^qH)&=H R_q,\quad \deg R_q\le q+1 &&(q=0,1,2).
\end{aligned}
\]
This degree argument divides only polynomial identities by the
common \(H\), not physical coordinates by zero \(b\).

If both \(b_z,H_z\) vanish at the zero mass slot, all scalar
and marked inputs above vanish there. Restrict to the other
ten rows and columns, where the weights are live; all these
laws survive. Scalar quadrature is unchanged, and the
positive scalar tests in the
[fifth-contact proof](../dirk14-nine-old-chronological-projection-cap/fifth-contact.md)
remain valid since \(H\perp BP_7\) and \(H_z=0\).
Thus there is no effective help in this case.

## First possible placement for a live \(H_z\)

Suppose \(H_z\ne0\). The first nonzero-mass clock is zero:
its two exact raw \(1,X\) equations would otherwise give
different diagonals. Before the first active proper clock,
all seen scalar inputs \(bX^2\) vanish. A zero-mass slot
there cannot produce \(H_z\). After only the first active
proper \(r\), the exact \(bX\) equation at the helper forces
the tap on \(r\) to vanish, and its \(bX^2\) input still gives
\(H_z=0\). So a live helper cannot appear before two active
proper clocks.

Now assume it appears immediately after the origin and the
first two active proper clocks \(r,u\). The earlier clocks
are exactly \(0,r,u\). On the complement \(C\) of the
helper, define \(h=H/b\) and let \(A_C\) be the retained
principal matrix conjugated by the **nonzero** retained
weights. In particular \(h(0)=0,\ h(r)=r^3/6\) and
\(T(X^3)(r)=3r/2\) by the first proper trapezoid.

On arbitrary retained coordinate vectors let
\[
       \ell(f)=H_z^{-1}\sum_{i\in\{0,r,u\}} A_{z,i} b_i f_i .
\]
The indices literally refer to the three earlier retained
slots. The helper scalar input is zero, so the actual
scalar read at that row gives
\(\ell(p)=T(p)(z)\) for every \(p\in P_5\).
There is never a division by \(b_z\). Set
\[
  Q(X)=\frac{X-z}{r-z},\qquad h'=Qh,\qquad
                   \widetilde A=A_C+(h'-h)\ell.
\]
The added rank-one action has zero row at the origin
(\(h=0\)) and at \(r\) (\(Q=1\)). From the \(u\) row
onwards all three earlier selectors are available including
self at \(u\). Consequently this correction is causal.

## True primitive and marked outputs after repair

For a polynomial input, the scalar component at the omitted
helper was zero even before restriction. Thus \(A_Cp\)
equals \(Jp+h T(p)\) on \(C\). The rank-one change yields
\[
   \widetilde A p=Jp+h'\widetilde T(p),\qquad
   \widetilde T(p)=
       (r-z)\frac{T(p)(X)-T(p)(z)}{X-z}+T(p)(z).
\]
The difference quotient is polynomial. This is the same
literal primitive \(J\). It gives
\(\widetilde T(1)=\widetilde T(X)=0,\ \widetilde T(X^2)=1\);
\(\widetilde T(X^3)\) is constant, and its value at \(r\)
is \(T(X^3)(r)=3r/2\).
The fourth and fifth scalar ratios now have degrees at
most one and two.

For \(q=0,1\), the true raw input \(Q X^qH\) has zero
helper component. Its restricted normalized output under
\(A_C\) is \(h S_q\) with
\[
                      S_q=\frac{R_{q+1}-zR_q}{r-z}.
\]
The actual same marked read at the helper has no self input
and gives \(\ell(X^q h')=S_q(z)\). Consequently the same
difference-quotient operation maps \(S_q\) to the new
marked ratio for \(\widetilde A(X^qh')\), reducing its degree
from at most \(q+2\) to at most \(q+1\). These two helper
equalities use the actual three raw marked actions; they
would not follow merely from the helper's assigned scalar
data.

The retained strict core now meets the hypotheses of the
[exact fourth-proper-contact obstruction](../dirk14-nine-old-local-second-all-delays/core.md).
There are nine retained proper labels, not just the three
before that obstruction. Hence this earliest effective
zero-mass helper cannot complete the fold. The argument
does not transfer a later helper supported on a later
actual scalar donor: using that selector at row \(u\)
would need a new causal argument.

~~~sh
python replay.py | diff - replay.txt
sha256sum -c SHA256SUMS
~~~
