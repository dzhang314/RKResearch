# The invisible moving-\(q\) one-line DIRK14 core has at most one doubled head clock

**Exact necessary result.** Consider real ordinary order
fourteen at width twenty, with original ranks
\((e_6,\ldots,e_{12})=(12,14,15,16,18,19,20)\), \(f_5=3\),
maximal clock-invariant \(U=\mathbb R u\subset M_4\) at
one forward clock \(\tau\ne1\), and true \(M_2=\mathbb Rq\)
with \(q\notin U\). Use grade rooted size minus one and
\(M_j=\operatorname{Ann}E_{13-j}\). Let
\[
 H=\{i:c_i\ne\tau,\ q_i\ne0\},\qquad
             g=Ac^{\odot2}-c^{\odot3}/3.
\]
Assume the original cubic \(g|_H=0\). Among the actual
rows of \(H\), at most one numerical \(H\) clock has more
than one member, and its multiplicity is at most two.
In particular not all numerical signed \(q\)-pools
are zero. This is not an exclusion of the hidden-cubic
branch, and no restriction on \(q|_\tau\) is assumed.

## 1. Original flags and a genuine hidden quartic trace

We use from the [original exterior-cut proof, §§1–2](../dirk14-width-twenty-low-nineteen-fourth-double-rank-one-moving-q-visible-exterior-cut/README.md)
only the original cyclic and forward flags, whose
derivations precede the use of visibility in §3:
\[
 M_3=q\mathcal P_1(C),\quad M_4=U\oplus q\mathcal P_2(C),
 \quad M_6=U\oplus q\mathcal P_4(C).
\]
They use maximality of \(U\), \(q\notin U\) and the
ordinary reversed detector; no premise on \(g|_H\) is
used. The initial clock is zero, \(Ac=c^{\odot2}/2\),
and the \(E_7\) scalar split is faithful. An off-\(\tau\),
\(q\)-zero raw has its true axis in \(E_7\); if it is
weighted, \(F_6,F_7\) vanish there; if it is unweighted
and not literally first, its axis is pure in \(F_6\)
by the anchored scalar Gram and the clock exit.
Call the weighted ones cleans and their other
nonliteral off-core pure axes the unweighted
exterior axes.

The [forward-band calculation, §1](../dirk14-width-twenty-low-nineteen-fourth-double-core-zero-dimension-two-terminal-fifth-three-trace-census/README.md#1-forward-bands-and-the-actual-local-sixth-gain)
applies only in its forward part, ending before
the first trace on its local clock-one set \(I\).
Its inputs are exactly the shared true forward flags
and the fifth-three rank, not its terminal or reverse
hypotheses. It gives \(f_3=1,f_4=2,f_6=5\),
\(F_5=F_4+CF_4\), noninvariant \(F_5\), and for
the maximal clock-invariant pure \(Z\subset F_6\),
\[
 z=\dim Z\le2,\qquad
 F_6=Z+w\mathcal P_{4-z}(C),\qquad
 F_4\subset Z+w\mathcal P_{2-z}(C).
 \tag{1}
\]
Here \(w\) is a genuine pure vector, not a fitted
scalar trace. In particular all unweighted exterior
axes lie in \(Z\) and there are at most two of them.

At the literal earliest proper raw of clock \(d\ne0\),
all earlier clocks are zero, so true \(C(2)\)
gives diagonal \(d/2\), and \(g=d^3/6\ne0\) there.
Such a row exists by the first scalar moment.
Because \(g\) is invisible on \(H\), zero at all cleans
and zero at the literal first, its support is within
the \(\tau\) fibre and the at most two unweighted
exterior axes. Thus it occupies at most three
numerical clocks. If \(g,Cg\) were independent,
they would give all of \(F_4\), and \(F_5\) would be
\(\operatorname{span}(g,Cg,C^2g)\). Its rank three
would require exactly three support clocks, so that
space would be invariant, a contradiction.
Therefore \(g\) is clock-local at \(d\) and lies in \(Z\).

There is \(v\in F_4\setminus Z\), since otherwise
\(F_5=F_4+CF_4\subset Z\). Its trace on \(H\) is
nonzero: if zero, clear the actual unweighted
exterior axes from \(v\); the remainder is pure in
\(F_6\) and supported only at \(\tau\), hence also in
\(Z\). By (1) write
\[
             v=\zeta+\ell(C)w,\qquad
       \zeta\in Z,\quad 0\ne\ell\in\mathcal P_{2-z}.
 \tag{2}
\]
The original \(4+7=11\) pairing gives
\(q\odot v\in M_6\), hence \(v_i=P(c_i)\) on \(H\)
for a nonzero \(P\in\mathcal P_4\). This is only the
trace of the actual \(v\). No scalar \(E_6|_H\)
hypothesis is made. The ordinary \(4+9=13\) pairing
gives \(b\odot v=\alpha u+qT(C)\) with \(T\in\mathcal P_2\).

There are at least two actual cleans even in this
invisible case. Put \(D=(X-\tau)P\); the contrast
\(b\odot D(c)-q(C-\tau I)T(c)\) is zero on \(H\)
and at \(\tau\), and elsewhere contributes only
\(b_i D(c_i)\) at cleans. Thus
\(\int_0^1D p=\sum_{\rm clean}b_iD(c_i)p(c_i)\)
for \(\deg p\le8\), by ordinary degree \(5+8=13\)
and signed degree \(1+2+8=11\). If there were at
most one clean, testing with \(p=D B^2\), for the
monic clean hull \(B\), would give the impossible
\(\int_0^1 D^2 B^2=0\).

## 2. Minimum distinct head counts and raw local rank

The unspecialized first part of
[exterior cut, §5, lines 250–271](../dirk14-width-twenty-low-nineteen-fourth-double-rank-one-moving-q-visible-exterior-cut/README.md#5-conditional-live-q-pool-refinement)
gives
\[
            B_*:=M_6+CM_6=U\oplus q\mathcal P_5(C)
                     \subset M_7,\qquad \dim B_*=7 .
\]
Its degree-six reflected detector differences are in
\(M_7\), not \(M_6\): the original \(6+7=13\)
Fubini test is against \(E_6\). This is before the
source's explicit live-pool hypothesis and depends
neither on \(g|_H\) nor on \(q|_\tau\). Put
\(S=\operatorname{supp}U\cup\operatorname{supp}q\).
The subspace of \(M_7\) supported on \(S\) is exactly
\(B_*\). Indeed \(B_*\) has codimension one, and a
weighted clean \(E_7\) axis cannot belong to \(E_6\):
multiplying by \(C-c_iI\) would force its scalar
\(E_6\) model to be zero by the faithful \(E_7\)
split, contradicting its nonzero weight. Such a clean
exists by §1 and lies off \(S\).

Let \(n_H\) count the distinct numerical clocks in
\(H\). Let \(V\) be \(U\) plus the span of the clock-local
restrictions of \(q\) at all clocks (including \(\tau\)
if nonzero), extended by zero. It is invariant and
contains \(B_*\). Its dimension is \(n_H+1\) if
\(q|_\tau\in U\), and \(n_H+2\) if \(q|_\tau\) is
independent of \(u\).

In fact \(\dim V\ge8\). If it were seven, then
\(V=B_*\subset M_7\) would kill the unit and, by clock
invariance, every clock power. In reflected physical
order take its clock-local causal quotient, with
projection \(\pi\), exactly as in the exterior cut.
The retained ordinary weights preserve scalar
moments. A degree-six reflected primitive discrepancy
projects into \(\pi M_7\) of rank one. Advancing the
omitted \(V\) input adds at most one more direction
modulo \(\pi M_7\), because \(NM_6\subset M_7\)
and \(V/M_6\) is one-dimensional. Thus the combined
error space has rank at most two. But at the first
three distinct nonzero retained ordinarily weighted
labels, inputs \(X(X-a)(X-b)(X-d)\mathcal P_2\)
give three independent scalar primitive reads:
the three labels exist by the positive square test
of their anchored ordinary hull, and simultaneous
zero values would impose four double roots in
degree at most seven. Retained input is causally
zero through those rows, a contradiction.
Consequently
\[
          n_H\ge7\ \text{if }q|_\tau\in U,\qquad
          n_H\ge6\ \text{if }q|_\tau\notin U.
 \tag{3}
\]

For a fixed numerical \(H\) clock \(a\), consider the
actual subset \(I_a=\{i\in H:c_i=a\}\), not any other
raws at that numerical clock. The trace \(E_6|_{I_a}\)
has full dimension \(|I_a|\). Otherwise a nonzero
local annihilating covector, extended by zero, is in
\(M_7\) and is supported on \(S\). Thus it is
\(\alpha u+q R(C)\) with \(R\in\mathcal P_5\).
It forces \(R=0\) at all other \(H\) clocks.
In the collinear case (3) supplies at least six of
these. In the independent case the zero vector
on the whole actual \(\tau\) fibre gives
\(\alpha u+R(\tau)q|_\tau=0\), hence \(R(\tau)=0\)
as well, giving at least six distinct roots in total.
Thus \(R=0\), and the remaining \(\alpha u\)
cannot be supported on \(I_a\), a contradiction.
The same support calculation gives
\(\dim E_6|_H=|H|-6\) in the collinear case or
\(|H|-5\) in the independent case: the allowed
polynomial space for its zero-extended annihilators
is respectively \(\mathcal P_5\) (with the
\(\tau\)-component canceled by \(u\)) or the
five-dimensional subspace \(R(\tau)=0\).
On \(H\), \(F_5=\operatorname{span}(g,v,Cv)\) and
its clock step are scalar of degree at most six.
Their genuine pure span has rank at least four in
\(F_6\), so \(E_6|_H\) has at most one additional
direction beyond scalar degree six, not
necessarily zero additional directions. In particular
\(|H|\le14\) in the collinear case or \(|H|\le13\)
in the independent case.

## 3. The doubled-clock restriction and its signed consequence

As \(0\ne g\in Z\) has zero \(H\)-trace, the actual
\(Z|_H\) has dimension at most \(z-1\).
It is clock-invariant and hence supported on at most
\(z-1\) distinct \(H\) labels: nonzero local
components at different labels are independent,
by the clock spectral projections. Here \(z\) is one
or two. On each numerical \(H\) block the \(E_6\)
trace from (1) is spanned by the constant vector,
the local \(Z\) trace, and the local \(w\) trace.

If \(z=1\), the \(Z\) trace on \(H\) is zero.
At any repeated clock \(a\) full local rank forces
\(w|_{I_a}\) nonconstant. But \(v|_{I_a}\) is
constant by its actual polynomial trace; (2) then
forces \(\ell(a)=0\). There is at most one such
label since \(\ell\) is nonzero affine. Its raw
multiplicity is at most two by the stated local span
and full local rank.

If \(z=2\), \(\ell\) is a nonzero constant. At each
label with zero \(Z\) trace, (2) makes the \(w\)
trace constant, hence there can be no repetition.
At the at most one label with nonzero \(Z\)
trace, (2) puts \(w\) in the span of the constant
and the at-most-one-dimensional \(Z\) trace.
Again that block's full local rank is at most two.

There are thus singleton \(H\) labels by (3), each
contributing a nonzero numerical \(q\)-pool: any
other raws at its label outside \(H\) have \(q_i=0\).
The signed moments through degree eleven of the true
\(M_2\) now require at least thirteen live numerical
pools by Vandermonde. In particular there are at
least thirteen distinct live \(H\) labels if the
\(\tau\) pool is zero and at least twelve if nonzero.
As two further true marks useful for subsequent reads,
\(b\odot g\in q\mathcal P_1(C)\) by \(3+10=13\)
and \(q\odot g\in U+q\mathcal P_3(C)\) by \(3+8=11\).
Both vanish on \(H\), so (3) forces the corresponding
clock polynomials to vanish identically. Therefore
\(b\odot g=0\) and \(q\odot g\in U\).
No arithmetic replay or unrestricted bound is involved.
