# A sixteen-row shifted inlet and the first obstruction of its fixed host

Continuing the [released fourteenth row](../erk12-seventeen-host-early-release-beta-five),
there is a genuine real strict fifteenth row at clock \(3/5\) with an
actual fourth-Beta output through size eight, and a genuine sixteenth
row at clock 1 with an actual third-Beta output through size nine.
All 200 and 486 original conditions, respectively, are replayed.
The five/four/three adjoint outputs are on one coherent physical
tableau, not on separate chosen scalar rules. No ordinary order-twelve
or improved real upper bound follows.

There is also a **structural limit**: keeping this first thirteen-row
host and its one-field \(H=G+\) exceptions, supported only on the
original eight active slots and the new slots, cannot continue all
of the required shifts at width nineteen. The new terminal at clock
1 is forced at the third-Beta handoff; the next handoff would require
a repeat of the same exceptional unit clock, which contradicts a
genuine marked rooted condition. This does not constrain a release
of the first thirteen rows, extra active old weights, or more
general defect fields.

## 1. A controlled adjoint extension on actual trees

Keep the normalized original \(F_t\) and the Beta \(\ell_m\) of the
previous packet. On the old active rows assume pointwise primitive
honesty for children of size at most four. Suppose p is exact for
\(\ell_{m+1}\) through size k, and r is exact for \(\ell_m\)
through size k on the same old strict tableau \(A_{\rm old}\).
For a fresh clock y avoiding the active clocks, define the
old coordinates of the new row of weights by
\[
 q_i=\frac{(1-y)r_i-(m+1)p_i}{c_i-y}.
\]
Coordinates outside the active set stay zero. Choose the new mass
by \(q_y=\ell_m(1)-\sum_{\rm old}q_i\), and, if it is nonzero,
append the literal incoming row
\[
             A_{\rm new,last}=(p-q_{\rm old}A_{\rm old})/q_y .
\]
Then \(qA_{\rm new}=p\), and \(q(C-yI)=(1-y)r-(m+1)p\), with p,r
padded. For \(y=1\) no reference r is needed. The constant equations
give the actual clock y, since \(\ell_mX=\ell_{m+1}1\).
The same identity propagates scalar polynomial accuracy through
degree k by induction, and the incoming primitive at the new site
is honest through size four, since \(n\ell_{m+1}X^{n-1}=\ell_mX^n\)
for these old honest children.

Through size \(k+1\le10\) every nonunary original tree has a child
of size at most four. Replace that child of size n by n leaves
pointwise at the active sites, then remove a leaf. The resulting
true tree of one lower size reads from the displayed q(C-yI)
identity and its already established q read, giving the original
target by \(\ell_m Xf=\ell_m f-(m+1)\ell_{m+1}f\).
The actual unaries are paid by \(qA_{\rm new}=p\). This is exact
rooted induction, not an implication from the flat conditions alone.

## 2. Two literal realizations

From the original ERK11 seed take its genuine fourth-Beta row
\(\widehat q_4\) on fourteen and the original \(\theta\) null through
seven. The row \(r_4=\widehat q_4-(\widehat q_4)_V\theta\) is exact
through seven and is supported on the first thirteen, since
\(\theta_V=1\). In terms of the old eight active clocks its
coefficient on U is \(-\ell_4(G)/s\), since \(r_4H=0\). Its other
seven entries are ordinary cardinal weights through degree six
after paying that entry. This equivalent formula is used in
the replay; it is exact because both systems uniquely determine
those eight coefficients. It does not rely on a candidate first-Beta
eleven claim.

Put \(p=q_5\) from the released fourteen, \(r=r_4\) with a padded
zero, \(m=4,y=3/5\) into the construction. The actual fifth-to-fourth
shift is paid, with fifteenth ordinary-Beta weight
\(-.0006326758825613\ldots\). Then set \(p=q_4,m=3,y=1\) to give
the distinct actual sixteenth row, with nonzero mass
\(-.00003175396037599\ldots\). Both steps are guarded on the
certified seed root box and all literal rooted conditions are
checked independently. The family of first releases can also
vary \(y=3/5\) locally without changing the ancestry.

## 3. Why this fixed-host single-field chain does not reach width nineteen

Assume a real width-19 order-twelve completion in this architecture.
In every relevant row \(w_m=b^\top A^m\), \(m=2,3,4,5\), assume
output support only on the original eight active sites and the
\(d=6-m\) new physical sites available before row \(19-m+1\).
Assume actual state honesty for children through size four on these
sites, and a single fifth-child shape mode: the normalized primitive
for a size-five child is \(c_i^5+H_i\varepsilon_{[t]}\) with at least
one \(\varepsilon\ne0\). On the original sites this H is unchanged:
\(H_i=G(c_i)\) except \(H_U=G(u)+s\). On each later physical site
\(x_j\) let \(\Delta_j=H_j-G(x_j)\) be arbitrary. These assumptions
hold for the explicit partial chain, but are not necessary for a
general order-twelve method.

Order twelve forces \(w_m\) to give exact scalar precision
\(11-m=5+d\) and \(w_m C^j H=0\) for \(0\le j\le d\), by using a
true size-five child with j leaves (the ideal scalar part is
already exact). Put \(P=(X-u)G\). For \(m=2,3,4,5\) the seed has
\(\ell_m(P X^k)=0\) for \(0\le k<d-1\) and
\[
       \ell_m(P X^{d-1})=(-1)^{d-1}\frac{5!}{m!}\ell_5(P)\ne0 .
\]
This follows from \(\ell_1P=\cdots=\ell_4P=0\) and \(X=1-(1-X)\),
and the guarded fifth-Beta moment of the previous packet.

The exceptional physical slots are U and the d new ones. If they
do not supply d+1 distinct labels with nonzero actual \(\Delta\),
test the mark condition against a monic polynomial of degree d
vanishing on all these effective labels and containing \(X-u\).
The evaluation remainder \(\sum w_{m,i}\Delta_i f(c_i)\) would
vanish, whereas \(\ell_m(Gf)\) has the nonzero leading moment above.
Thus all d new deviations are nonzero and their labels distinct
from one another and u, even if one equals a nonexceptional old
clock. With \(W_d=\prod_{j=1}^d(X-x_j)\), their separate cardinal
tests now give
\[
 w_{m,x_j}\Delta_j(x_j-u)W'_d(x_j)
                         =(-1)^d\frac{5!}{m!}\ell_5(P).
\]
Comparing with \(w_{m+1}\), all new coordinates of
\[
                         w_m(C-x_d I)+(m+1)w_{m+1}
\]
cancel: for \(j<d\), use \(W'_d(x_j)=(x_j-x_d)W'_{d-1}(x_j)\);
the last coordinate is zero separately. The surviving row is
supported on the original eight active sites, kills H, and pays
\((1-x_d)\ell_m\) on scalar degrees through \(4+d\).

For \(m=3,2\), hence \(d=3,4\), if \(x_d\ne1\) this would give
at least degree-seven scalar exactness and the actual H zero
on the same eight fixed active coordinates. Their scalar rule
through degree seven is unique. Its U mass \(\ell_m(\ell_U)\) is
incompatible with H: \(s\ell_m(\ell_U)+\ell_m(G)\) is separated
from zero for each m (about \(-.000960715\) and \(-.0113341\),
respectively). Thus \(x_3=x_4=1\), contrary to the earlier
genuine exceptional-label test for \(d=4\). This excludes the
specified fixed early host, without searching or dropping the
first nonlinear square at higher grades.

An earlier release changing a previous non-u height of H is a
genuinely new control: it changes the number of original exceptional
labels before any of the appended clocks are fixed. The last
obstruction does not apply to that inlet.

## Replay

Use Python 3 and python-flint. Set RK_RESEARCH_DIR to the research
directory, and optionally RK_PRIOR_RESEARCH_DIR to a directory
holding the prerequisite release packet. The replay checks both
strict extensions, the genuine fixed-host Beta-2 and Beta-3
failures in the scalar/H block, and the exact moment recurrence.

    sha256sum -c MANIFEST.sha256
    python3 -B verify.py | cmp - verify.log
