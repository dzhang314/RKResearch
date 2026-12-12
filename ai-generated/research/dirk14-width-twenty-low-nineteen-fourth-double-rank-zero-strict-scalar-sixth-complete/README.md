# The strictly supported cyclic fourth double cannot have scalar sixth trace

**Scoped theorem.** In a real ordinary lower triangular twenty-stage
Runge–Kutta method of order fourteen with actual ranks
\[
 (e_6,\ldots,e_{12})=(12,14,15,16,18,19,20)
\]
and \(\dim U=0\) for the maximal clock-invariant subspace of
\(M_4\), the strict-support cyclic trace at grade six cannot
be exactly scalar \(\mathcal P_6(c)\) on its physical support.
Grade is rooted size minus one, \(M_j=\operatorname{Ann}E_{13-j}\).
This applies at either fifth rank. In particular it excludes
the one-raw active affine pole when \(f_5=4\); it does not
exclude an active pair or the nonscalar strict trace.

## 1. Pay the exact exterior ranks and scalar amplitude saturation

The
[strict cyclic ingress](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-equal-support-and-strict-pole-ingress/README.md)
gives
\[
 M_4=\xi\mathcal P_3(C),\quad M_5=\xi\mathcal P_4(C),
 \quad M_6=\xi\mathcal P_5(C),\quad
 B_*=\xi\mathcal P_6(C)\subset M_7,
\]
with \(B_*\) the exact subspace of \(M_7\) supported on
\(R=\operatorname{supp}\xi\). The signed \(\xi\) moments
vanish through twelve. Thus
\(\dim E_6|_R=|R|-7\); if the trace is scalar
\(\mathcal P_6\), it has rank seven and \(|R|=14\).
A repeated clock within \(R\) would give a localized
relation killing \(E_6\); such a relation would lie
in the true cyclic \(M_4\) by the clock steps through
\(E_9\), which is impossible. Hence there are exactly
fourteen distinct active labels and six exterior raws.

Every exterior axis is actually in \(E_7\).
At a weighted clean \(i\), \(F_6(i)=0\) by
\(6+7=13\) with the axis and \(b_i\ne0\);
\(F_7(i)=0\) follows from the unit clock exit.
The weighted clean clocks are therefore distinct,
and one at zero is necessarily the literal first,
by comparing the scalar model of its actual axis
at the initial zero and at that axis. Each
unweighted exterior axis other than the possible
literal first is pure \(F_6\): the anchored
\(E_7\) scalar Gram first pays purity in \(F_7\);
clock-locality gives \(F_6\). Let their span be \(K_0\),
let \(m_c\) be the number of weighted cleans, and
write \(\ell=1\) if the literal first is an
unweighted exterior, and zero otherwise.

The maximal invariant pure space in \(F_6\) has
rank at most two here. At \(f_5=3\), use the
[forward fifth-three cap, §1](../dirk14-width-twenty-low-nineteen-fourth-double-core-zero-dimension-two-terminal-fifth-three-trace-census/README.md#1-forward-bands-and-the-actual-local-sixth-gain):
rank three would make \(F_5=Z\) with its omitted
advance of rank at most one, failing two
proper detectors. At \(f_5=4,\ f_4=2\), use
[the genuine forward cap, §1](../dirk14-width-twenty-low-nineteen-fourth-double-core-zero-line-fifth-four-complete/README.md#1-the-true-fifth-trace-and-its-maximal-forward-core).
At \(f_5=4,\ f_4=3\), an invariant \(Z\) of rank
three would put \(F_4\) inside \(Z\) by that same
one-exit backward degree cap \(2-\dim Z<0\);
then \(F_4=Z\) and the single fifth exit fails
two proper detectors. These use only the true
forward flag. Thus \(\dim K_0\le2\) and
\(m_c+\ell=6-\dim K_0\ge4\).

For each \(f\in F_6\) let \(P\in\mathcal P_6\)
be its scalar trace on \(R\). Its genuine ordinary
mark is \(b\odot f=\xi T(C)\in M_6\) with
\(\deg T\le5\) by \(6+7=13\). The whole physical
contrast \(bP(C)-\xi T(C)\) vanishes on \(R\),
and on every exterior its only possible
contribution is \(b_iP(c_i)\). Therefore
\[
       \int_0^1 P(x)p(x)\,dx
           =\sum_{\rm weighted\ clean} b_iP(c_i)p(c_i),
                                     \qquad \deg p\le7 .
\tag{1}
\]
The ordinary degree is at most thirteen and
the signed degree at most twelve. The kernel of
the trace is exactly \(K_0\): a zero trace has
only unweighted exterior pure entries, vanishes at
the literal first, and each \(K_0\) axis is pure.
Hence the trace has rank \(5-\dim K_0=m_c+\ell-1\).
Its clean amplitudes determine it by the
positive degree-six Gram.

If \(\ell=0\) and a clean is non-Gauss, the
\(L_7\) moment in (1) gives one nontrivial
amplitude equation. If instead all cleans are
Gauss then the literal first is active in \(R\),
so \(P(0)=0\). The reproducing kernel at any
Gauss clean is proportional to its \(L_7\)
quotient and is nonzero at zero; this is one
nontrivial amplitude equation as well. In either
case the rank \(m_c-1\) exactly fills the
specified hyperplane. If \(\ell=1\), the actual
rank \(m_c\) forces every clean Gauss by the
\(L_7\) equation, and the entire amplitude
space is available. Thus \(m_c\ge4\) without
the ghost, or \(m_c\ge3\) with it and actual
Gauss cleans. This is saturation of a genuine
profile bank, not a count of assumed free taps.

## 2. Exact old forward and reverse endpoint reads

Apply
[the fixed and real clean-profile gates, §§1–3](../dirk14-width-twenty-deficient-twelfth-low-nonplateau-complete/README.md)
with precisely the axis, trace and amplitude data
just paid. The needed profile families can be
read directly from (1): use the degree-six
reproducing kernels at the actual clean clocks
and the one saturated amplitude constraint.
Gauss kernels are \(L_7/(x-c_i)\) up to nonzero
scale and, without the ghost, the profiles
have the paid zero at zero. The true \(E_7\)
axis models and clean reciprocal evaluations
give the same non-Gauss clean pencil
\(M=L_6-(\lambda x-1)L_7\); their two-kernel
differences give the actual \(M\)-quotient profiles.
Nothing in these families requires an older
\(M_1\), a different \(M_2\), or a grade-eleven
clock step.

For each such true \(F_6\) lift subtract it
from its scalar polynomial, clearing the
unweighted exterior \(K_0\) coordinates by
their genuine \(F_6\) axes. The remaining
actual input is supported just on the
selected weighted cleans, provided the
literal ghost, if present, is killed by
the stated polynomial's factor \(x\).
At any earlier clean, the physical \(A\)-read
is zero. The scalar primitive difference
is in the true \(F_7\), which vanishes at
that clean. This pays the old 105-role
Gauss gate, the 60-role \(\lambda=0\) non-Gauss
gate, and the three-later \(\lambda\ne0\)
non-Gauss gate exactly. There are enough
proper cleans in the first two by the
count above. For the three-later gate,
the only residual count is four non-Gauss
cleans with the literal weighted origin,
in physical order \(0,r,a,t\), \(\lambda\ne0\).
The old forward equation (3) there is
paid by exactly the two-later primitive
model \(M/[(x-a)(x-t)]\).

For the reverse equation, put
\(G=M/[x(x-r)(x-a)(x-t)]\).
All \(G\mathcal P_2\) are actual \(F_6\)
profiles by the already saturated bank.
Write the actual \(b\odot f=\xi T_0(C)\)
for the lift of \(G\), \(\deg T_0\le5\).
The lift of \(x^2G\) has degree-at-most-five
ordinary mark as well. Comparing on the
fourteen actual active labels forces
\(\deg T_0\le3\), since \(x^2T_0\) has degree
at most seven. Thus for \(P=(x-t)G\) the
actual input
\[
                         bP(C)-\xi(C-tI)T_0(C)
\]
has scalar degree at most five and a
genuine \(M_5=\xi\mathcal P_4(C)\) mark.
The true reflected primitive error is
in \(M_6\), zero at the weighted clean
\(t\). Its actual input is identically
zero through that reversed row, because
it is supported only on the earlier
forward cleans \(0,r,a\).
This pays exactly the independent
reverse equation (4) of the pinned proof,
with the nonzero actual \(b_t\), proper
distinct labels and \(H(r)\ne0\) from
\(\lambda\ne0\). The published final
origin-clean elimination now applies.

Thus the true scalar sixth trace under
these ranks is impossible. In the
\(f_5=4\) active-pole case with one raw,
the prior strict-pole census gave
\(E_6|_R=\mathcal P_6+V_\rho\) with
\(\dim V_\rho=r_\rho-1=0\), so that
specific one-raw pole is excluded too.
No arithmetic or Lean run is added.
