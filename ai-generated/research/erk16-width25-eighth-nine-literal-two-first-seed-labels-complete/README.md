# Two first-seed labels are impossible with a literal original terminal

Let a strictly explicit original 25-stage Runge–Kutta tableau
have ordinary rooted order sixteen over a field with \(16!\ne0\).
Use rooted sizes minus one as grades. Assume \(f_8=9\), and that
the actual nonzero first reverse seed
\[
                         s=A^{\mathsf T}b-yb,\qquad y=1-A\mathbf1
\]
has exactly two numerical reflected labels. If the **original
physical terminal** \(t\) is literal, \(e_t\in E_8\), then this
chart is impossible. It covers all four to six actual first-seed
sites in the
[two-label census](../erk16-width25-eighth-nine-two-first-seed-labels-physical-census/README.md),
not just opposite physical pairs. A nonliteral original terminal
is not covered.

The proof extends the two-finisher strict reconstruction,
not a claim that the original full fibres can be pooled
coordinatewise at every rooted grade.

## 1. Pay uniformity on both full fibres through the seventh grade

Write \(S_a,S_z\) for the full physical first-seed supports
at the two numerical labels \(a,z\), sorting the labels
so their physical finishing indices satisfy \(i_a<i_z\).
The original census gives
\[
 U=K s_a+K s_z=E_{13}^{\perp},\qquad
       Ns_a=h,\quad Ns_z=-h+\kappa s_a,\qquad
 L_j=U+hK[Y]_{\le j-2}(y)\quad(2\le j\le6).
\]
Here \(s_a,s_z\) are the actual signed fibre rows, with each
separate sum zero by the paid constant and linear first-seed
moments. Strictness places \(h=Ns_a\) strictly before the last
nonzero member \(i_a\) of the entire earlier-finishing fibre,
therefore also before \(i_z\). This uses no adjacency and
permits all interleavings of the remaining members.

The census also earns uniform \(F_5\)-reads on each full
fibre: \(sF_5\subset U\) by the cyclic degree-three refund
and the four genuine quotient labels outside \(a,z\).
The [all-paid original literal rank jump](../erk-written-even-literal-all-fields/README.md)
and strict lower pure growth give
\((f_5,f_6,f_7)=(5,6,7)\), since \(f_8=9\).
By the two genuine one-rank intermediate advances and the
paid outgoing gains, \(F_6=F_5+YF_5\) and \(F_7=F_6+YF_6\).
Invariance of either old space would cost three, not one.
It follows that the whole \(F_7\), and hence \(E_7\) after
adding scalar clock polynomials, is uniform on both original
fibres. This assertion does not extend uniformly to \(E_8\).

## 2. The actual strict deletion and the rooted product budget

Delete only the two finishers. At each deleted \(i_m\),
\(m=a,z\), reconstruct a column from the other members of
its full fibre by the linear rule
\[
                 (R v)_{i_m}
                =-\sum_{j\in S_m\setminus\{i_m\}}
                      \frac{(s_m)_j}{(s_m)_{i_m}}v_j.
\]
Here retained coordinates are identified by their original
indices. All donors in the sum are strictly earlier than
\(i_m\), even if the two fibres are interlaced.
The separate signed sum zero means the coefficients sum to
one. Thus \(R\) sends the constant to the constant and
commutes with the original and retained clock marks.
It acts as identity on retained coordinates. Write \(\Pi\)
for restriction, and
\[
 B=\Pi A R,\quad \beta=R^{\mathsf T}b,\quad
        \ell=e_{i_a}/(s_a)_{i_a}-e_{i_z}/(s_z)_{i_z}.
\]
Every redirected tap goes to a stage strictly earlier than
the deleted donor, so \(B\) is strict and has the retained
original clocks. The reconstruction identity on original
columns is
\[
 v-R\Pi v=e_{i_a}\frac{s_a^{\mathsf T}v}{(s_a)_{i_a}}
          +e_{i_z}\frac{s_z^{\mathsf T}v}{(s_z)_{i_z}}.
\]
Because \(s_a^{\mathsf T}R=s_z^{\mathsf T}R=0\), it proves
\(AR=RB+\ell h^{\mathsf T}\), taking the retained version
of \(h\) on the right. The kernel of \(R^{\mathsf T}\) is \(U\).
No nonzero coordinate of \(h\) has been deleted.

Since \(R\Pi\) fixes \(E_{13}\), the actual retained
rooted vectors of \(B\) through size fifteen are the
original restrictions. Induct at each root: each child
vector needed has size at most fourteen and is copied
exactly by reconstruction, and coordinatewise multiplication
commutes with **restriction**. No global multiplicativity
of reconstruction is needed for this assertion.
In particular \(E_j,F_j\) through grade thirteen are
isomorphically restricted and all their dimensions and
separations used below are preserved, including \(f_8=9\).

For the lifted product comparison, a factor produced by a
child of size \(d\) is its one-edge advance, of grade \(d\).
For a root of size at most sixteen the sum of these child
sizes is at most fifteen. Thus at most **one** such factor
can have grade at least eight; all others lie in \(E_7\)
and are constant on each **full physical fibre**.
Same-clock linear reconstruction commutes with a pointwise
product having all but one factor constant on each fibre:
their constants can be pulled through the single linear
reconstruction on that fibre. This is the precise available
multiplicativity, not a multiplicativity assumption for two
unrestricted large factors. In particular the output of
\(B,\beta\) through size fourteen is unchanged.

For clarity the two possible high error comparisons are
the same as for actual pairs: the only size-fifteen error
is an \(\ell h^{\mathsf T}\phi\) leakage at a unary root
with size-fourteen child, since \(h\) kills \(E_{12}\).
At size sixteen, only a leaf-plus-size-fourteen child
or a unary root with size-fifteen child can use that
leakage. The other factors of the former are the literal
clock, and the latter can have the additional \(A\ell\)
term if it is double unary. Thus the exact two-read
strict repair calculation also transfers when needed.
The literal exclusion below does not require a successful
size-fifteen or size-sixteen repair.

## 3. Transfer the low weighted tests and the original terminal debit

The original midpoint annihilator projects to the full
retained cover \(E_8^\perp=h K[Y]_{\le4}(y)\), since its
kernel \(U\) is killed and restriction is an isomorphism
on \(E_8\). A retained annihilator may be lifted by zero at
the deleted coordinates, so there is no loss in the converse
direction. All genuine pure grades and the forward primitive
law through \(F_8\) have already been preserved.

The original scalar moments transfer exactly, since every
scalar polynomial is respected by same-clock reconstruction.
For the ordinary weighted fits of a pure column \(w\in F_j\),
use the original test \(b(Y^k w)\odot v\) against \(v\in E_8\)
at \(j+k\le7\). The factor \(Y^k w\) is constant on the full
fibres by Section 1, so the lifted weighted product is exactly
the retained \(\beta\)-pairing, even though \(v\) need not be
uniform. The same holds for the anchored scalar test of any
\(F_8\)-column because the other factor there is a scalar
clock polynomial. The genuine \(hF_3,hF_4\) fits and the
\(\beta\)-weighted reverse port follow exactly from the
projection of the original flags and the transpose of
\(AR=RB+\ell h^{\mathsf T}\); multipliers of \(h\) have
no support on deleted sites. These are the respective
paid ordinary and signed budgets of the
[low-fit proof](../erk16-width25-eighth-nine-two-first-seed-double-crop-low-fits/README.md),
not an assumption of full ordinary order on \(B,\beta\).

The original terminal has nonzero output, since otherwise
an original strict width-24 prefix would preserve order
sixteen. Since the literal axis is in \(E_8\) and \(s\)
kills it, \(s_t=0\); strictness then gives \(y_t=0\).
It lies in neither first-seed fibre, survives both deletions
with \(\beta_t=b_t\), and the original monomial flags vanish
there. Exactly as in the
[original terminal debit](../erk16-width25-eighth-nine-two-first-seed-pairs-late-suffix/README.md#1-count-physical-head-sites-not-just-quotient-components),
the original \(L_8,L_9\) have ranks at most \(11,13\) after
debited evaluation at the actual live unit \(t\).
If the class of \(h\) modulo \(U\) had exactly six or seven
numerical components, its completed marked span with \(U\)
would be invariant of rank eight in \(L_7\) or rank nine in
\(L_8\), with outgoing gain respectively four or five.
Those gains give ranks at least twelve or fourteen in exactly
the prohibited windows. Hence \(h\) has at least eight actual
numerical support labels, unchanged by deletion. This count
depends on the two invariant **rows** and the true live unit,
not the number of physical members of either seed fibre.

## 4. Apply the literal obstruction on the preserved data

The preceding steps supply each input of the
[flat repeat and fourth-fit proof](../erk16-width25-eighth-nine-two-first-seed-double-crop-repeat-exit/README.md):
the flat ranks, literal blind space, all low fits, preserved
pure primitive grades, and full midpoint cover. Therefore
the positive fourth fit is earned and \(m_h-n_h\le6\),
where \(m_h,n_h\) count actual retained \(h\)-sites and
labels. If all numerical \(h\)-pools vanished, each label
would require at least two distinct physical sites; since
\(n_h\ge8\) this would violate the bound. Thus there are
at least fourteen genuinely nonzero \(h\)-pools by the
original degree-twelve scalar \(h\)-moments.

The [literal four-site scalar exit](../erk16-width25-eighth-nine-literal-two-first-seed-pairs-complete/README.md)
from Section 2 onward now applies unchanged to these
**23 retained physical sites**. Its reverse and global
ports are the weighted projections already paid above;
its forward primitive acts on the actual retained pure
space. Five distinct contrasts, three literal blind axes,
fourteen \(h\)-sites and the retained live unit exhaust the
23 coordinates. This forces exactly the same two physical
origin alternatives. Both are excluded over every paid
field by the proved actual forward masks and reverse
conditions there. No step of this application uses
individual original pair sums on the retained fibre mates;
those weights are the genuine \(\beta=R^{\mathsf T}b\)
throughout. This contradiction proves the literal
two-label exclusion, including the original five- and
six-site physical cases.
