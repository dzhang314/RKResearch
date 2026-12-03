# Six and five noncontact labels are impossible for the two-mean F10 tail

A nine-row compensated reverse tail on the actual
[four-contact F10 bank](../erk12-f10-four-contact-two-means)
cannot have ordinary order 12 with five or six distinct noncontact
labels. We also give an exact necessary reduction at four labels.
Together with the earlier nine-, eight-, and seven-label exclusions,
only **three or four** noncontact labels remain in the specified F10
topology. This neither excludes an unrestricted 19-stage method nor
constructs a new upper bound.

The mechanism is a rank-one error in three consecutive actual pure
primitive equations. After a true chronological projection, one
normalized donor cannot support a second distinct receiver, even
with repeats, arbitrary zero primary, and signed or exterior clocks.

## 1. Setup and rank growth

Let \(m\in\{4,5,6\}\) be the number of noncontact labels and
\(l=9-m\) the number of losses. Use the strict raw reverse operator
\(M\), clock mark \(C\) at reflected time \(T=1-X\), raw masses
\(\lambda\), group map \(U\), and \(L=\ker U\) of dimension \(l\).
Put \(N(T)=\prod_i(T-u_i)\) over the group labels, and \(K_4(X)\)
for the contact product, including primal zero. The scalar rule
is exact to degree 11. Use the same actual cofactor and paired
high equations as in the
[seven-label filtration](../erk12-f10-seven-label-true-filtration):
\[
 K_4(1-u_i)(U\delta_w)_i=q_w(u_i)/N'(u_i),\qquad
        \deg q_w\le |w|-l,\quad |w|\le5.
\]
The high covectors \(\eta_h\) kill the actual deviations and match
pure moments of \(\ell_h\) through degree five. The two independent
primitive directions \(h\mapsto\ell_h\) are earned in the original
forward construction. At least three noncontact groups have
nonzero pooled masses by the degree-eleven nodal positivity test
in the [eight-label proof](../erk12-f10-eight-label-two-mean-veto).

Write \(S_j\) for the actual deviation span through grade \(j\), and
\(D=M\lambda-C\lambda,\ \Delta=MC\lambda-C^2\lambda/2\).
The word transition gives \(C S_j,\ M S_j\subseteq S_{j+1}\).
If \(S_j=S_{j+1}\subseteq L\) for \(j\ge2\), a strict quotient
by this \(C,M\)-invariant subspace would make the first two
primitives exact, impossible on a strict system with any
nonzero ordinary mass at a nonzero clock. In fact the second
primitive alone is impossible: the first live nonzero clock sees
no earlier marked weight. Grouped masses are preserved in this
quotient. If \(D\ne0\), \(S_2\) already has rank at least two:
otherwise \(D,\Delta,CD,MD\) would all lie on the invariant
line of \(D\), giving the same contradiction. If \(D=0\),
\(S_2=\mathbb R\Delta\ne0\). Consequently, as long as all pooled
defects through grade \(j\ge2\) vanish,
\[
    \dim S_j\ge j\quad(D\ne0),\qquad
    \dim S_j\ge j-1\quad(D=0).                            \tag{1}
\]

For clarity, the strict quotient and the non-invariant projected
baseline are both available in any dimension used here. For a
\(C\)-invariant \(V\subseteq L\), split its basis by clock (the
projectors onto the eigenspaces are polynomials in \(C\)). Take
reduced echelon pivots, earliest first within each group of
equal clocks. The projection \(\pi\) removes those coordinates
by subtracting each pivot's multiple of its basis vector;
every modified coordinate is later and has the same clock.
The section \(J\) inserts zeros at the pivots. Then
\(\pi M J\) is strict in the retained chronological order:
a change to an entry in column \(j\) can occur only from a
pivot row strictly after \(j\), and at a still later coordinate.
Both section and projection commute with the clocks, and
\(U\) is preserved because the discarded subspace lies in \(L\).
If \(M V\subseteq V\), this is the actual quotient. Otherwise
it is a strict baseline plus the actual leakage from \(V\).

We also use the latest-representative section \(J_U\) of \(U\)
from the seven-label proof. The grouped matrix \(R=UMJ_U\)
is strict in latest-representative order. For each \(j\), the
actual pure read is
\[
 UM C^j\lambda=R\bar C^j\bar\lambda+
                        UM C^j(\lambda-J_U\bar\lambda),
 \qquad \bar\lambda=U\lambda.                            \tag{2}
\]

## 2. Degree-safe high rank and pure triples

If the pooled cofactor space fills \(\mathcal P_{5-l}\),
a high covector killing \(L\) has grouped values
\(K_4\mathcal P_2\), by leading interpolation at \(m\) labels.
This cannot hold for a nonzero high direction: the polynomial
\(Q=K_4p-\ell_h\) vanishes at primal zero, and testing \(Q/X\)
in the high pure equations gives \(\int X(Q/X)^2=0\), contrary
to its nonzero true contact values. In particular
\[
       \dim(S_5\cap L)\le l-2
            \quad\text{if the pooled space fills }\mathcal P_{5-l}.
                                                                  \tag{3}
\]
The restriction of the two high directions to \(L\) then has
rank two, and both kill every deviation.

When \(S_5\cap L=L\), both high covectors descend. If their
grouped representations have at most one cubic coefficient
in addition to \(K_4\mathcal P_2\), or one free atom in addition
to that same shape, a nonzero linear combination eliminates the
extra coefficient, giving exactly the previous contradiction.
In particular, at first pooled grade \(k=l+1\), marked span
\(q_k\mathcal P_{5-k}\) is impossible with constant \(q_k\)
(the grouped representatives are \(K_4\mathcal P_3\)), or with
an affine \(q_k\) vanishing at a group (interpolate
\(q_k\eta_h/K_4\) as a cubic, divide out its actual root, keep one
atom). If the first live raw zero is a noncontact singleton,
a full cofactor space \(T\mathcal P_{4-l}\) has that same
one-atom obstruction. These arguments never require scalar
moments of degree 12.

Here is the pure-triple test used below. Suppose a strict actual
baseline \(R_0\) has three consecutive pure equations with
one fixed primary column \(P\):
\[
 R_0 C_0^{j}\lambda_0+d_jP=C_0^{j+1}\lambda_0/(j+1).
                                                                  \tag{4}
\]
For \(j=1,2,3\), \(d_1\ne0\) by the first live nonzero-clock
argument. Before the first nonzero \(P\), all nonzero-clock
masses are zero by the strict second primitive. Thus the
first primary row has nonzero clock and mass; normalize its
clock and the ordinary/primary ratio to 1. At a later
\(P=0\) row with nonzero clock, while earlier live marked
ordinary data occupy only that one clock, the three pure
equations force zero mass: a nonzero mass would require
its clock ratio both \(3/2\) and \(4/3\). Zero clocks have
no marked pure data. At a repeated primary row at clock 1,
the one effective history requires
\((r-1)/2=(r-1)/3=(r-1)/4\), so \(r=1\) and no new
marked donor feature is added. Thus induction before the
second distinct primary clock needs no rank assumption on
unmarked or nonlinear histories. At that second distinct
primary clock \(s\), the normalized weighted tap must equal
\[
           (s^2r-1)/2=(s^3r-1)/3=(s^4r-1)/4 .
\]
Clearing denominators gives \((s-1)^2=0\), a collision
also excluding \(s=0\). Since the preserved grouped masses
contain at least two distinct nonzero live clocks, the process
cannot stop after only one such primary clock. This rejects (4).
If \(P\) is known live on every group and the three equations
are instead \(j=0,1,2\), just use the first two groups: the
first is nonzero by \(d_1\ne0\), and the same undivided test
with exponents \(1,2,3\) rejects the second.

## 3. There can be no first nonzero pooled defect through grade five

Let \(k\) be its grade if one exists, so \(l\le k\le5\).
A nonzero cofactor \(q_k\) and its marks span
\(q_k\mathcal P_{5-k}\). All cofactor interpolations and marks
in this range have degree below the number of groups.

**First \(k=l\).** The cofactor is constant and the marks fill
\(\mathcal P_{5-l}\). By (1) and (3), \(D=0\) and
\[
                        S_5\cap L=S_{k-1},\qquad
                        \dim S_{k-1}=l-2 .
\]
If \(l=3\), this is the exact one-hidden-line frame of the
[seven-label finish](../erk12-f10-seven-label-single-hidden-veto).
Indeed \(S_2=\mathbb R\Delta\), \(C\Delta\) stays on this line,
and \(UM\Delta\ne0\) or the line would be invariant. The
grade-three profile \(MC^2\lambda-C^3\lambda/3\) is a constant
multiple of \(M\Delta\) modulo \(\Delta\); its residue on the
first true nonzero raw clock is again \(2\Delta/3\) in that
clock's units. The same projected propagation and early
determinant apply. Here the positive test numerator
\(T q_3\,K_4(1-T)/(1-T)\) has degree at most **four**
because \(q_3\) is constant, so its cardinal sum vanishes
even at six labels. Thus \(l=3,\ k=3\) is excluded.
For \(l=4,5\) use the general projection below.

**Next \(D\ne0\) and \(k>l\).** By (1), only \(k=l+1\) is
possible, and \(S_{k-1}=L\). The first marked span is
\(q_k\mathcal P_{5-k}\); an extra direction would fill
\(\mathcal P_{5-l}\), contrary to (3). The constant and
group-root cases were just rejected, so \(q_k\) is affine with
off-group root and its amplitude \(P\) is live on all groups.
The map \(UM|_L\) kills \(S_{k-2}\), which has dimension
at least \(l-1\) by (1). Its image is a nonzero line, since
zero gives an invariant quotient and exact pure second
primitive. It is the line of \(P\) by the word transition.
Now (2) with the exact grouped low pure equations gives (4)
for \(j=0,1,2\) since \(k\ge4\). Its first two groups collide.

**Next \(D=0,\ k=l+1\).** By (1), \(S_{k-1}\) has dimension
at least \(l-1\). There is no extra cofactor beyond
\(q_k\mathcal P_{5-k}\) by (3). If \(S_5\cap L=L\), the
first live raw zero must be a noncontact singleton, since
every deviation vanishes at that physical coordinate and
\(L\) would otherwise have a vector live there. Then \(q_k\)
has this actual root, giving the one-atom obstruction.
Consequently \(S_5\cap L=S_{k-1}\) has dimension \(l-1\).

**The general projection for these \(D=0,\ k\ge4\) cases.**
Let \(V=S_{k-1}=S_5\cap L\), so \(C V\subseteq V\) by the
word transition. The raw image of \(S_k\) in the projection
by \(V\) has dimension one: all its pooled cofactors are
constant multiples of \(q_k\), since their marks to grade
five stay in \(q_k\mathcal P_{5-k}\), and the unpooled
kernel is exactly \(V\). Denote the projected column by
\(P\). Since \(\pi MV\subseteq \pi S_k\) and
\(C^j(\lambda-J\pi\lambda)\in V\), the projected pure
equations for \(j=1,2,3\) have the common primary \(P\).
They are exact below grade \(k\), and any grade-\(k\)
pure remainder is also a constant multiple of \(P\).
Using the strict baseline with earliest pivots removed,
these are exactly (4), impossible by the pure triple.

**Last possible \(D=0,\ k=l+2\).** Only \(l=3,\ k=5\)
occurs. Here \(S_4=L\) and the actual first live zero is
again a noncontact singleton. All grade-five cofactors
are in \(T\mathcal P_1\). That full space fails by the
one-atom argument, so the cofactor space is a line.
The map \(UM|_L\) kills \(S_3\) of dimension at least
two, and has nonzero image precisely the first primary
line. Now the grouped equations (2) give (4) for
\(j=1,2,3\) with no grade-four or earlier remainder,
again impossible. A larger \(k\) violates (1).

## 4. If all pooled through-five defects vanish

In this case \(UM|_L\) kills \(S_4\), since \(MS_4\subseteq
S_5\subseteq L\). If its rank is at most one, (2) and the
exact subgroup pure equations for \(j=1,2,3\) again give
(4) (rank zero already contradicts strict pure grade two).
For \(l=3,4\), (1) gives \(\dim S_4\ge3\), so this covers
six and five labels completely. For \(l=5\), either
\(D\ne0\) or \(\dim S_4\ge4\) would likewise make the map
have rank at most one. Therefore four labels can remain
only if
\[
       US_5=0,\qquad D=0,\qquad
       \dim S_4=3,\qquad
       \ker(UM|_L)=S_4,\qquad \operatorname{rank}(UM|_L)=2 .
\]
No assertion about existence is made on this remaining
rank-two leakage case. Three labels are outside this note.

## Replay

With Python 3 and SymPy run:

    sha256sum -c MANIFEST.sha256
    python3 -B verify.py | cmp - verify.log

Use RK_RESEARCH_DIR for the canonical research directory if
replaying externally. The checker pins the previous filtration
and single-axis closure, verifies the arbitrary-rank co-clock
projection algebra, the repeat and the true pure triple
identities, and the degree bounds for the used dual cases.
No Lean claim is made.
