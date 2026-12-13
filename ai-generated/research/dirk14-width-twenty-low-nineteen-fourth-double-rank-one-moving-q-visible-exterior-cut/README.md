# Four ordinary weighted exterior clocks in the visible moving-\(q\) one-line core

**Exact necessary condition.** Take a real ordinary lower triangular
twenty-stage Runge–Kutta tableau of order fourteen with original ranks
\((e_6,\ldots,e_{12})=(12,14,15,16,18,19,20)\) and \(f_5=3\).
Grade is rooted size minus one, \(M_j=\operatorname{Ann}E_{13-j}\)
and \(F_j\) is the forward pure flag. Let the maximal clock-invariant
subspace of \(M_4\) be \(U=\mathbb R u\) of dimension one, on a
single forward clock \(\tau\), with \(\tau\ne1\) (proper in the
reflected convention). Let \(q\) be the genuine line generator of
\(M_2\) and assume \(q\notin U\). On the actual support
\[
       H=\{i:c_i\ne\tau,\ q_i\ne0\},
       \qquad g=Ac^{\odot2}-c^{\odot3}/3 ,
\]
suppose \(g|_H\ne0\). Then there are at least **four distinct
ordinary weighted exterior clocks off \(\tau\)**, meaning actual
rows \(i\) with \(c_i\ne\tau,\ q_i=0,\ b_i\ne0\).
In particular \(|H|\le14\). The result is a count, not an
exclusion of this visible chart. The signed \(q\)-pool refinement
in §5 is separate and is not needed for this count.

## 1. Actual bands through grade six

For a polynomial, \(q\mathcal P_j(C)\) denotes the space of
its pointwise clock multiples through degree \(j\). The
clock advance gives \(C^kq\in M_{2+k}\).
A first dependence of \(q,Cq,\ldots,C^kq\) modulo \(U\) at any
\(k\le3\) would make \(U+\operatorname{span}(q,\ldots,C^{k-1}q)\)
a clock-invariant subspace of \(M_4\) containing \(q\), since
all earlier powers lie in \(M_4\). This contradicts maximality
and \(q\notin U\). The actual ranks \(2,4,5\) give
\[
       M_3=q\mathcal P_1(C),\qquad
       M_4=U\oplus q\mathcal P_2(C),\qquad
       M_5=U\oplus q\mathcal P_3(C).
\tag{1}
\]

We use the following elementary causal quotient, for either
orientation. For a clock-invariant subspace \(V\), reduce a
basis within each numerical clock class, with distinct first
nonzero pivot rows in physical order in that orientation,
normalized on their own pivot and zero on the other pivots.
Subtracting the pivot multiples leaves zero pivot coordinates;
let \(\pi\) retain the other entries and \(E\) reinsert zeros.
Each subtraction affects only its own clock, at rows after
its pivot except for that pivot itself. Thus the quotient
commutes with the clock, and \(\pi A E\) (or \(\pi N E\)
in reflected physical order) is lower triangular. In
particular \(I-E\pi\) has image in \(V\). This quotient is
only used for original primitive reads, not asserted to be a
smaller tableau of full order.

To see that \(M_5\) is noninvariant, work in reflected
physical order with transpose operator \(N\), reflected
clock \(Y=I-C\), and original ordinary vector \(v\) in that
order. The true order budget gives
\(N(vP(Y))-vJP(Y)\in M_5\) for scalar \(\deg P\le4\), where
\(JP(x)=\int_0^xP\). In fact test against \(E_8\): the
original \(A\)-write has grade at most nine, and ordinary
Fubini changes the primitive from forward time to the
reflected clock, with \(9+4=8+5=13\). Also \(NM_5\subset M_6\)
by the true \(A E_7\subset E_8\) pairing.

If \(M_5\) were invariant, take the above quotient with
\(V=M_5\). The numerical moments of \(\beta=\pi v\) are
still exact on \([0,1]\): the removed vectors lie in \(V\),
which kills the unit and is clock invariant. Let \(a,b\)
be the first two distinct nonzero retained clocks with an
actual \(\beta\)-live row; their existence follows from the
positive square of the hull of all live clocks if there
were at most one nonzero clock. For
\(P=X(X-a)(X-b)\mathcal P_1\), the true retained input
\(\beta P\) vanishes through both chosen first rows.
The original primitive difference after projection lies
in \(\pi M_6\): the grade-four error is killed, and the
advance of the omitted physical input is from \(NM_5\).
This space has rank one. But the two scalar primitive reads
are independent: if both are zero, \(JP\) has double
roots at \(0,a,b\), impossible in degree at most five
unless \(P=0\). Thus \(M_5\) is noninvariant.
By (1), dependence of \(C^4q\) on \(U+q\mathcal P_3(C)\)
would make \(M_5\) invariant. We obtain
\[
                         M_6=U\oplus q\mathcal P_4(C).
\tag{2}
\]
No regularity or signed-pool assumption has entered (2).

## 2. Shared forward flags and the genuine exterior axes

First earn the literal first-zero flag on the original tableau.
Its last ordinary weight cannot be zero, since literal deletion
of a zero last weight and its row against the lower triangular
tableau would give order fourteen at
[width nineteen](../dirk14-width-nineteen-original-complete-audit/README.md).
The original \(D_1\) is zero by full \(E_{12}\); hence the
last-row correction in the
[original forward-rank ingress, §§2–3](../dirk14-width-twenty-original-terminal-rank-ingress/README.md#2-uniform-width-20-caps-and-terminal-alternatives)
is trivial here. The grade-six positive scalar pairing gives
\(e_6=f_6+7\), so \(f_6=5\). In the cited common forward
argument a nonzero \(C(2)\) defect forces \(f_3\ge2\)
and \(f_6\ge f_3+4\), contrary to five. Thus the original
\(Ac=c^{\odot2}/2\), and at the literal first row
\(c_1^2=c_1^2/2\) gives \(c_1=0\).
This is the shared first-zero flag in
[the forward ingress, §1](../dirk14-width-twenty-full-twelfth-low-eighteen-support-reduction/README.md#1-two-exact-reverse-flags).
We do not use that source's \(e_{11}=18\), its different \(M_2\),
or any of its support conclusions. The rest of the pure-axis
argument uses only actual forward ranks and grades.

There are at least eight distinct numerical clocks. At
most six would contradict the positive square of their
hull, by order fourteen. At seven, their monic hull
would be orthogonal to \(\mathcal P_6\), hence monic
shifted \(L_7\), impossible because their labels
include the literal clock zero. A scalar polynomial of
degree at most seven that evaluates to a pure \(F_7\)
field is orthogonal to \(\mathcal P_6\) by the ordinary
degree-thirteen pairing; thus it is a scalar multiple
of \(L_7\). At the literal first row it has value zero
because pure fields vanish there and \(c_1=0\). Since
\(L_7(0)=-1\), the polynomial is zero. Thus the true
\(E_7\) scalar split is direct, as is the smaller
\(E_6\) split, and the actual \(e_6=12,e_7=14\) give
\(f_6=5,f_7=6\).

In this situation neither \(F_6\) nor \(F_7\) can be
clock invariant. If \(V\) were either of them and
invariant, use the **forward** causal quotient above.
The ordinary functional kills \(V\), so with
\(\beta^{\mathsf T}=b^{\mathsf T}E\) and \(w=\pi\mathbf 1\)
the moments of the retained numerical weights
\(\beta_i w_i\) are exact. Take the first two distinct
nonzero clocks \(a,b\) with a scalar-live retained row
(\(w_i\ne0\)); moments again assure two such labels.
For \(P=X(X-a)(X-b)\mathcal P_1\), the retained input
\(w P\) is zero through these rows. The original
\(AP(c)-JP(c)\in F_5\subset V\) is killed by projection.
The other possible discrepancy comes from the advance
of the omitted input in \(V\). For \(V=F_6\) its image
modulo \(V\) is in \(F_7/F_6\), of rank one. For
\(V=F_7\) its image modulo \(V\) also has rank at most
one because \(AF_6\subset F_7\) and \(f_7-f_6=1\).
Thus the two reads cannot fit the two independent
primitive values just proved by the double roots.
It follows that \(F_7=F_6+CF_6\) and that the kernel of
the clock exit from \(F_7\) is exactly \(F_6\):
it contains \(F_6\) and is proper.

For any exterior raw \(i\) off \(\tau\), \(q_i=0\) and
(2) give the true individual \(e_i\in E_7\).
If it is weighted, the original \(6+7=13\) ordinary
pairing forces \(F_6(i)=0\), then \(F_7(i)=0\)
by the true clock exit. Two such weighted exterior
axes cannot share a clock, since the scalar model of
one would need both zero and one at that label.
For the same reason any such clean of clock zero is
literally first. If the exterior raw \(i\) is unweighted
and not literally first, its \(E_7\) scalar model is
orthogonal to \(\mathcal P_6\) by testing the original
axis in the ordinary product. It is a multiple of
\(L_7\), zero at the literal first row, hence zero.
The actual axis is therefore pure \(F_7\); as a clock
eigenvector it lies in \(F_6\) by the just proved exit
kernel. This is a clearing of physical axes, never a
substitution of their ordinary weights.

## 3. The protected off-core cubic contrast

By the true \(3+8=11\) pairing, \(q\odot g\in M_5\).
By (1) this earns a scalar \(P\in\mathcal P_3\) with
\(g_i=P(c_i)\) on \(H\). It is nonzero by the stipulated
visibility there. Separately the ordinary product
\(b\odot g\in M_3\) by \(3+10=13\), so
\(b\odot g=q L(C)\) with \(\deg L\le1\) by (1).
The contrast
\[
            b\odot (C-\tau I)P(c)- q\odot(C-\tau I)L(c)
\]
is zero on \(H\) and on every raw at \(\tau\); elsewhere
its entries are \(b_i (c_i-\tau)P(c_i)\).
Write \(D(X)=(X-\tau)P(X)\) and let \(\mathcal C\) denote
the actual ordinarily weighted exterior off-\(\tau\) rows,
with distinct labels by §2. For every \(\deg Q\le9\) we have
\[
           \int_0^1 D(X)Q(X)\,dX
                   =\sum_{i\in\mathcal C} b_i D(c_i)Q(c_i).
\tag{3}
\]
Indeed the ordinary budget is \(4+9=13\), and the
\(q\)-moment budget is \(1+1+9=11\) from the true
\(q\in M_2\). This also works for \(L=0\); it does not
assume a visible ordinary cubic mark.

## 4. The actual count is at least four

Let \(B\) be the monic hull of \(\mathcal C\).
If at most two clocks occur, take \(Q=DB^2\)
in (3), of degree at most eight. This gives
\(\int_0^1D^2B^2=0\), impossible.
If exactly three occur, take \(Q=B\mathcal P_6\)
in (3), through degree nine. The nonzero \(BD\),
of degree at most seven, is orthogonal to
\(\mathcal P_6\); it is a nonzero multiple of \(L_7\).
Thus all three clean clocks are distinct proper
Gauss roots, as is \(\tau\), and \(P(0)\ne0\).
The literal first raw has zero clock and \(g=0\).
It cannot be at \(\tau\), or in \(H\) by \(P(0)\ne0\);
with all three weighted exterior labels proper it
must be an unweighted exterior ghost.

Let \(a\) be the actual earliest of the three weighted
exterior cleans, and \(t,z\) the other two, physically
later. Put \(Q_0(X)=X(X-\tau)(X-a)\) and use the actual input
\[
                         Q_0(C)[P(c)-g].
\]
Its scalar model is \(X(X-\tau)(X-a)P(X)\);
the pure product has grade at most six.
It is zero on \(H\), all actual \(\tau\) rows,
the literal ghost and the clean \(a\).
Clear the remaining unweighted exterior entries
with the genuine \(F_6\) axes just proved.
The result is supported only on the two later actual
cleans. Its true \(A\)-read at \(a\) is zero, and
its grade-seven pure difference vanishes at \(a\).
Its primitive there, up to a nonzero scalar, is
\[
                       J\!\left[\frac{X L_7(X)}
                                           {(X-t)(X-z)}\right](a).
\]
This contradicts the
[fixed 105-role polynomial result, §2](../dirk14-width-twenty-deficient-twelfth-low-nonplateau-complete/README.md#2-fixed-gauss-and-three-later-gates):
the two later roots \(t,z\) are actual distinct roots
of \(L_7\), and \(a\) is another such root.
Only this polynomial fact is reused, not its older
rank, support, or tableau hypotheses.

It follows that \(n_{\mathcal C}\ge4\). The invariant
line has a nonzero generator killing the unit, and
needs at least two actual supporting raws at \(\tau\).
These and the at least four weighted exterior raws
are disjoint from \(H\), giving \(|H|\le14\) at width
twenty.

## 5. Conditional live-\(q\)-pool refinement

This section is unused in §§1–4. The same reversed
detector proves that \(M_6\) is noninvariant: if invariant,
the projected discrepancy for degree at most six
and the omitted advance are both in \(\pi M_7\),
of rank two. The original \(6+7=13\) Fubini pairing
pays that discrepancy. The first three distinct
nonzero retained weighted detections, with inputs
\(X(X-a)(X-b)(X-d)\mathcal P_2\) of degree at most
six, require rank three by four double roots in
degree at most seven. Thus (2) gives the direct
\(B_*:=M_6+CM_6=U\oplus q\mathcal P_5(C)\) of rank seven.

Put \(S=\operatorname{supp}U\cup\operatorname{supp}q\).
An actual weighted exterior axis off \(\tau\) in
\(E_7\) cannot belong to \(E_6\): multiplication by
\(C-c_iI\) would annihilate that axis, forcing its
\(E_6\) scalar model multiplied by \(X-c_i\) to be
pure in the direct grade-seven split. Its scalar
model would therefore be zero, contradicting its
nonzero ordinary weight. Consequently \(M_7\) has an
entry off \(S\); its subspace supported entirely on
\(S\) is exactly \(B_*\), by their codimension one.
Restrict further to vectors supported on \(H\).
For \(\alpha u+q T(C)\in B_*\), clearing the
\(\tau\)-part means \(\alpha u+T(\tau)q|_\tau=0\)
as vectors on the whole actual \(\tau\) fibre.
If \(q|_\tau\) is independent of \(u\), both its
coefficients must vanish and this gives dimension
five. If \(q|_\tau\in U\) (including zero), one
uniquely chooses \(\alpha\) for each \(T\in\mathcal P_5\),
and the dimension is six. By actual trace duality
\(\dim E_6|_H\) is respectively \(|H|-5\) or \(|H|-6\).

If at least one numerical \(q\)-pool is nonzero,
the moments through degree eleven force at least
thirteen nonzero pools by Vandermonde, and hence
at least twelve distinct off-\(\tau\) visible-support
labels. The nonzero cubic \(P\) has at most three
zeros, so \(g,Cg,C^2g,C^3g\) are independent.
The first three fill \(F_5\) of rank three; all four
belong to \(F_6\), of rank five. On \(H\) their
profiles are scalar through degree six, so the true
\(E_6|_H\) has rank at most eight (scalar through
six plus one direction). Thus in the independent
\(q|_\tau\) case \(|H|\le13\). These tighter counts
are necessary, not a contradiction: the literal
width maximum need not be exceeded. No all-zero-pool
subcase or other core dimension is classified here.
No arithmetic or Lean run was added.
