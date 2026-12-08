# Core cubic structure in the remaining single-clock two-escape chart

**Theorem.** Retain the real strict width-nineteen
ordinary ERK12 aligned full-spread chart
\[
 bA=b(I-C),\quad (f_5,f_6)=(5,7),\quad
 F_6=F_5+CF_5,\quad W=L_5=\operatorname{Ann}E_6,
 \quad\dim(W+WC)=7
\]
with single-clock second adjoint \(h\), forward
clock \(a\) and reflected clock \(1-a\ne0\).
Then the forward invariant pure core is exactly
\(U=\mathbb R d\), and its first two genuine heads
are
\[
 \begin{gathered}
 d=Ac-c^{\odot2}/2,\quad v=Ad,\quad
 \theta=c_2\ne0,\quad d_2=-\theta^2/2,\\
 F_3=\mathbb Rd+\mathbb Rv,\quad
 F_4=\mathbb Rd+vP_1,\quad
 F_5=\mathbb Rd+vP_2+\mathbb Rw,\quad
 F_6=\mathbb Rd+vP_3+wP_1 ,
 \end{gathered}
\]
where \(P_j=\mathbb R[X]_{\le j}\)
and the sums are direct.
Here \(d_i\in\{0,d_2\}\), all its nonzero
entries have clock \(\theta\), and \(d\odot v=0\).
The actual first-five cubic reserve is
\[
 \begin{gathered}
 t=c_3\ne0,\quad c_4=c_5=2t,\quad
 v_3=-\theta t^2/4,\quad v_4=-4v_3,\quad v_5\ne v_4,\\
 Av=(tI-C)v,\quad A_{54}\ne0,\quad
 w=A((C-tI)v).
 \end{gathered}
\]
The two actual pure identities are
\[
 v^2=vR_3(c)+wQ_1(c),\qquad
 F(c)-e_{19}=a_0d+vM_3(c)+wN_1(c),                            \tag{1}
\]
where \(F=XD_5,\ a_0=F(\theta)/d_2\)
and subscripts bound polynomial degrees.

Write \(g=hA,\ B=\operatorname{diag}(b)\)
and use the exact backward row flag
\[
 W=\mathbb Rh\oplus gP_2\oplus\mathbb R\sigma,\qquad
 W+WC=\mathbb Rh\oplus gP_3\oplus\sigma P_1.
\]
Then
\[
 \begin{gathered}
 Bd=\lambda h,\quad Bv=\beta h+\alpha g,\quad
 h\odot v=\chi h,\quad
 Bw=\eta h+gT_2(c)+\mu\sigma,\\
 \chi=-\beta(1-a)^2 .
 \end{gathered}                                               \tag{2}
\]
If \(\lambda=0\), \(h\odot d=0\) and there
are at most two actual \(d\)-peers.
If \(\lambda\ne0\), \(a=\theta\), all
\(h\)-active positions are dirty for \(d\),
\(\chi=\beta=0\), and \(d\) has two or
three individual nonzero entries (at least
two are \(h\)-active).
Any two \(d\)-peers with different \(w\)-reads
force \(Q_1(\theta)=N_1(\theta)=0\).

In the branch \(\alpha=0\), necessarily
\[
         Bw\notin\mathbb Rh,\quad Q_1=0,\quad
         v^2=vR_3(c),\quad v_5=0.                            \tag{3}
\]
Thus the actual escaping cubic has a
uniform polynomial fit \(R_3\) at every
nonzero \(v\)-entry, with at least five
distinct active clocks.

In the branch \(\alpha\ne0,\ \mu=0\),
there is a nonzero cubic factor \(P\) of
the fixed polynomial \(F\) such that
\[
 \begin{gathered}
 P=R_3+\alpha^{-1}T_2Q_1,\qquad
                 g\odot v=gP(c),\\
 u=w-\alpha^{-1}vT_2(c),\quad
 Bu=(\eta-\beta T_2(a)/\alpha)h,\\
 v^2=vP(c)+uQ_1(c),\qquad
 F=P(M_3+T_2N_1/\alpha).                                    \tag{4}
 \end{gathered}
\]
At every off-\(h\)-clock active \(g_i\),
\(b_i,v_i\ne0,\ d_i=0,\ v_i=P(c_i)\),
and \(w_i=v_iT_2(c_i)/\alpha\).
These are singleton nonzero \(g\)-pools
at at least nine different labels.

These statements are structural restrictions
on the remaining core chart. No unrestricted
real bound beyond 19--20 is claimed.
Written exact original-coordinate linear
algebra; no native Lean certificate.

## 1. Transfer of the forward structure

The
[one-clock noncore completion](../erk12-nineteen-aligned-five-seven-two-escape-single-adjoint-noncore-complete/README.md)
now proves \(d\in U\) in the present chart,
and the
[two-escape structure](../erk12-nineteen-aligned-five-seven-two-escape-structure/README.md)
gives \(\dim U\le3\).
Sections 1 and 2 of the
[multiclock core cubic theorem](../erk12-nineteen-aligned-five-seven-two-escape-core-cubic/README.md)
through the independent fifth head use
only this forward premise,
the actual full spread \(F_6=F_5+CF_5\),
the general invariant-intermediate Hermite
gain and the real width-eighteen no-duplicate
bound. In particular their proof of \(U=\mathbb Rd\)
does not use \(Bd=h\odot d=0\)
or the multiclock localized row rank.
For clarity the main logical steps are:
\(f_3\ge2\) by the first-three strict
row argument; \(f_4\le3\) by the
actual clock preimage of \(F_6\)
inside \(F_5\); equality
\(f_3=2,f_4=3\) and noninvariant \(F_4\)
by the general invariant-space gain.
Three active \(d\)-clocks would make
\(F_4\) invariant, two would put
the localized \(d^2\) in invariant
\(F_3=\langle d,Cd\rangle\) and give
the invariant first-five duplicate.
Thus \(d\) has a single clock.
The genuine \(v=Ad\) cannot be in \(U\):
otherwise the same invariant \(F_3\)
argument gives a duplicate.
Its four consecutive marks modulo \(U\)
are independent by maximality of \(U\),
and if \(\dim U=2\), their span in
\(F_5/U\) would have only a one-step
dimension gain, contrary to full spread.
This gives \(U=\mathbb Rd\) and the
displayed true lower flags.
The localized pure \(d^2,d\odot v\)
in \(F_6\) hence equal \(d_2d,0\),
from their actual second reads.

The first-five reserve calculation
of §2 of that core theorem uses
precisely these lower flags and products,
along with the no-duplicate bound.
It gives the displayed \(t,v_3,v_4,v_5\)
and \(Av,w\) identities exactly.
The nonzero \(w_5\), with \(w\) zero
through physical4, proves it is the
independent fifth direction on the
equal-clock pair 4,5.
The full spread gives the final \(F_6\)
decomposition. No multiclock local
rank or support-count conclusion is
imported from its subsequent sections.
The true pure square and marker then
give (1), with the \(d\)-coefficients
calibrated at physical2, where \(v_2=w_2=0\).

## 2. Localized ordinary and second-adjoint products

The actual backward flag and its
maximal invariant part \(K=\mathbb Rh\)
come from §1 of the two-escape structure.
The actual total-grade pairings give
\(Bd\in K\) (localized and in \(W\)),
\(Bv\in L_3=\langle h,g\rangle\),
and \(Bw\in W\). The row \(h\odot v\)
is localized and lies in \(W\) by
\(2+3+6=11\), so it is a multiple
\(\chi h\). Likewise \(h\odot d\)
lies in \(K\).

At the first actual reverse nonzero
ordinary score with nonzero reflected
clock, the
[single-clock resonance theorem](../erk12-nineteen-aligned-fifth-single-clock-resonance/README.md)
gives \(b_i\ne0,\ h_i=-b_i(1-a)^2\ne0\),
and \(g_i=0\) there by strictness
(it is the first nonzero \(h\)-read
in reverse order).
Calibrating \(Bv=\beta h+\alpha g\)
and \(h\odot v=\chi h\) there proves
\(\chi=-\beta(1-a)^2\).
If \(\lambda=0\), this same score
has \(d_i=0\) by \(Bd=0\), so
the localized \(h\odot d\in K\)
is zero. If \(\lambda\ne0\),
every \(h\)-active peer must have
\(d_i\ne0,\ b_i\ne0\), hence its
clock is \(a=\theta\), and \(v_i=0\)
from \(d\odot v=0\). Thus \(\chi=0\)
and \(\beta=0\).

At any \(d\)-peer the local \(E_6\)
features reduce to \(1,w\), because
\(d_i=d_2,\ v_i=0\) at that
one clock.
If \(\lambda=0\), every \(d\)-peer
is \(h\)-silent. Three or more such
peers would give a nonzero localized
axis combination on that subset
annihilating \(1,w\), hence in
\(K=\mathbb Rh\), impossible since
\(h\) is zero on the subset.
Thus there are at most two.
If \(\lambda\ne0\), four or more
would give two independent localized
annihilators, again impossible;
there are at least two \(h\)-active
peers since \(h\mathbf1=0,\ h\ne0\).
This proves the two-or-three count.
Comparing (1) on any two \(d\)-peers
with different \(w\)-reads gives
\(Q_1(\theta)=N_1(\theta)=0\).

## 3. The two elementary product alternatives

Multiply the genuine pure square
in (1) by \(B\) and use (2):
\[
       \beta\chi h+\alpha(g\odot v)
        =\beta R_3(a)h+\alpha g R_3(c)+Bw Q_1(c).             \tag{5}
\]

If \(\alpha=0\), both \(Bd,Bv\)
are in \(\mathbb Rh\).
The
[nonlocalized ordinary image theorem](../erk12-nineteen-aligned-five-seven-two-escape-single-adjoint-nonlocalized-image/README.md)
says \(BF_6\not\subset\mathbb Rh\),
so \(Bw\notin\mathbb Rh\).
Equation (5) gives \(Bw Q_1\in\mathbb Rh\).
By the exact direct sum for \(W+WC\),
a nonzero affine multiplier of
\(Bw\notin\mathbb Rh\) cannot belong
to that line: if its \(gP_2\) component
is nonzero, its polynomial product
in \(gP_3\) is nonzero; if its
\(\sigma\) component is nonzero,
its coefficient in the independent
\(\sigma P_1\) is nonzero.
Thus \(Q_1=0\), giving the uniform
nonzero cubic fit \(v^2=vR_3(c)\).
A nonzero \(v\)-column supported
on at most four numerical labels
would have all its clock-localizations
in \(vP_3\subset F_6\) by interpolation,
contrary to \(v\notin U\).
Hence it has at least five distinct
active labels.
At the first paired clock \(c_4=c_5\),
\(v_4\ne0\) and \(v_5\ne v_4\)
now imply \(v_5=0\).

Now take \(\alpha\ne0,\ \mu=0\).
Equation (5) gives
\[
        g\odot v=gP(c)+\kappa h,\qquad
 P=R_3+T_2Q_1/\alpha,\quad\deg P\le3 .
\]
At the first reverse \(h\)-score
\(g=0,\ h\ne0\) as above,
so \(\kappa=0\).
At any \(g\)-active off-\(h\)-clock,
\(b_i v_i=\alpha g_i\ne0\)
and \(d_i=0\) from \(Bd=\lambda h\).
The last identity gives \(v_i=P(c_i)\).
Moreover \(Bw=gT_2(c)\) there,
so \(w_i=v_iT_2(c_i)/\alpha\).
Two such peers at one clock
would have equal \(1,d,v,w\)
features. Their nonzero localized
contrast is forbidden off \(h\)'s clock.
Thus each such clock has precisely
one active \(g\)-read, yielding a
nonzero pool. There are at least
four effective \(g\)-labels
modulo \(K\) by the actual row flag,
so some off-clock pool is nonzero.
Its true scalar moments through
degree eight require at least ten
distinct nonzero \(g\)-pools;
at most one is the \(h\)-clock.
Thus at least nine distinct original
nonterminal off-clock readings above
hold. At each the marker (1) gives
\[
           F(c_i)=P(c_i)
                   (M_3+T_2N_1/\alpha)(c_i).
\]
The two polynomials have degree at
most six, so these nine reads give
the identity in (4).
Since \(F\) has degree six and the
two factors have degrees at most
three, each has degree exactly
three. Thus \(P\) is a nonzero
scalar multiple of a cubic factor
of the fixed \(F\), with three
simple fixed roots.
Finally the true grade-five head
adjustment \(u=w-vT_2(c)/\alpha\)
preserves the forward direct sums.
Its diagonal image and new square
are exactly the two remaining
identities in (4), by (1),(2).
No statement about unweighted raw
or quiet \(v\)-amplitudes is inferred.

These are purely exact structural
consequences on the open core chart.
