# The hidden moving-\(q\) proper core cannot have collinear core \(q\) restriction

**Exact scope.** Retain real ordinary lower triangular
order fourteen, width twenty, original ranks
\((e_6,\ldots,e_{12})=(12,14,15,16,18,19,20)\), \(f_5=3\),
maximal clock-invariant \(U=\mathbb R u\subset M_4\) at one
forward clock \(\tau\ne0,1\), true \(M_2=\mathbb Rq\)
with \(q\notin U\), and original cubic \(g|_H=0\)
on \(H=\{i:c_i\ne\tau,\ q_i\ne0\}\).
If \(q|_\tau\in U\) on the entire actual core fibre,
this chart is impossible. The
[local mass proof](../dirk14-width-twenty-low-nineteen-fourth-double-rank-one-moving-q-hidden-local-mass/README.md)
already excluded \(K=0\); the proof below uses only
\(K\ne0\). There is no count or support assumption
on the core raws or \(u\). The case of independent
\(q|_\tau\) at a proper clock remains open.

## 1. Original local evaluation and its reverse contrast

Use \(v\in F_4\), \(P\in\mathcal P_4\),
\(m_\tau=(P(c)-v)|_\tau\) extended by zero,
and \(K=b^{\mathsf T}m_\tau\ne0\) from the mass proof.
In particular \(m_\tau\in E_7\), \(b\odot v\in M_4\)
and
\[
 \int_0^1 P(X)p(X)\,dX
    =\sum_{\rm real\ clean\ i}b_iP(c_i)p(c_i)+Kp(\tau),
                                       \quad p\in\mathcal P_9.
 \tag{1}
\]
A real clean is an actual ordinarily weighted raw
off \(\tau\) with \(q_i=0\).
Let \(\mathbf1_\tau\) be the actual full core
indicator, \(b_\tau=b\odot\mathbf1_\tau\) the
ordinary vector there extended by zero, and
\(B_\tau=b^{\mathsf T}\mathbf1_\tau\).
The collinear core restriction makes \(\mathbf1_\tau\)
annihilate \(M_6=U\oplus q\mathcal P_4(C)\) since
\(u\) and the local \(q\) restriction kill the unit.
Thus \(\mathbf1_\tau\in E_7\).
By the local mass formula \(K=P(\tau)B_\tau\), since
the local \(q\)-pool is zero. In particular
\(B_\tau P(\tau)\ne0\).

The actual covector
\[
                         \ell_\tau=b_\tau/B_\tau
\]
evaluates the scalar model at \(\tau\) on all of
\(E_7\). For any \(f\in F_6\), the actual
\(7+6=13\) pure pairing with \(\mathbf1_\tau\in E_7\)
gives \(b_\tau^{\mathsf T}f=0\).
Clock locality gives the same against \(CF_6\),
and the true
[forward flag](../dirk14-width-twenty-low-nineteen-fourth-double-rank-one-moving-q-visible-exterior-cut/README.md#2-shared-forward-flags-and-the-genuine-exterior-axes)
\(F_7=F_6+CF_6\) pays the full pure vanishing.
On scalar polynomials its value is evaluation at
\(\tau\), since its support is at \(\tau\) and
\(\ell_\tau^{\mathsf T}\mathbf1=1\).
This does not assert pure vanishing on any
individual raw of the core.

The corresponding evaluation of \(b\odot m_\tau\)
on \(E_6\) is \(K\) times this functional, again by
the actual \(7+6=13\) pairing and clock support.
The difference \(b\odot m_\tau-K\ell_\tau\) thus
annihilates \(E_6\); being supported only at
\(\tau\), it also annihilates \(CE_6\).
By scalar degree advance and \(F_7=F_6+CF_6\),
the actual \(E_7=E_6+CE_6\). Hence the difference
is in \(M_6\). Its support at \(\tau\) forces its
cyclic coefficient of degree at most four to
vanish at the at least six distinct \(H\) clocks.
Therefore the exact full covector identity is
\[
                        b\odot m_\tau=P(\tau)b_\tau+\alpha u .
 \tag{2}
\]
The \(u\) term has zero genuine transpose read at
every real clean, since \(A^{\mathsf T}u\in M_5\)
and \(M_5\) has zero entries outside the support
of \(U\) and \(q\).

## 2. An actual physical support dichotomy

For a real proper clean at index \(j\), let \(J_j\)
be the set of actual core raws strictly after it.
There are two exact alternatives.

* If \(b|_{J_j}\) is not in the span of \(u|_{J_j}\),
  linear duality gives a true vector \(h_\tau\)
  supported on \(J_j\), orthogonal to \(u\), with
  \(b^{\mathsf T}h_\tau\ne0\).
  It is orthogonal to local \(q\) as well, hence to
  \(M_6\), so \(h_\tau\in E_7\).
  It is an available later *input sample*, with all
  of its physical support later than \(j\).
* If \(b|_{J_j}\) lies in the span of \(u|_{J_j}\),
  subtract a suitable multiple of \(u\) from
  \(\ell_\tau\) so that the resulting covector is
  supported strictly **before** \(j\).
  Since \(u\in M_4\) annihilates \(E_9\), this
  change does not affect scalar model evaluation
  on \(E_7\). It gives a legitimate pooled output
  read at \(\tau\) when all chosen inputs are
  supported later than \(j\) or at \(j\) itself.
  The same tail proportionality and
  \((A^{\mathsf T}u)_j=0\) also give
  \[
                       (A^{\mathsf T}b_\tau)_j=0 .
  \tag{3}
  \]
  In fact there is no core raw at \(j\); earlier
  entries in this column are zero by triangularity,
  and its genuine later sum equals the corresponding
  multiple of \((A^{\mathsf T}u)_j\).
  By (2), \((A^{\mathsf T}(b\odot m_\tau))_j=0\).

These use actual physical supports of vectors and
covectors, not physical row positions assigned
to a numerical sample.

## 3. Forward masks and exact label coverage

The mass proof shows there are at least two real
cleans, and that the proper \(\tau\) label is in
the true common Gauss or non-Gauss root bank.
For non-Gauss write
\(M=XW_\lambda=L_6+(1-\lambda X)L_7\),
\(W_\lambda=H_*-\lambda L_7\),
\(H_*=(L_6+L_7)/X\).
An origin clean, if any, is the literal first.
If there are only two real cleans, testing (1)
with the three-node hull times \(\mathcal P_6\)
forces \(P\) times that hull proportional to \(L_7\).
So all three labels are proper Gauss roots
and the literal first is an unweighted exterior
ghost (as in the
[proper pair proof, §1](../dirk14-width-twenty-low-nineteen-fourth-double-rank-one-moving-q-hidden-proper-pair-core-complete/README.md)).
In particular every non-Gauss allocation has at
least two proper real cleans.

Use the true \(E_6\) masks on two or three selected
proper samples as in
[the proper pair proof, §2](../dirk14-width-twenty-low-nineteen-fourth-double-rank-one-moving-q-hidden-proper-pair-core-complete/README.md);
only its scalar-kernel construction is used here.
It requires actual clean axes and, if selected,
any clock-local \(h_\tau\in E_7\) of nonzero mass,
not a pair or a detecting row at \(\tau\).
Indeed \(B_*=M_6+CM_6\) annihilates those actually
supported vectors, and the true rank-one \(M_7\)
restriction gives their exact clean hyperplane as
in the mass proof. Christoffel--Darboux thus gives
scalar models
\((XW/S)\mathcal P_{k-2}\) on \(k=2\) or \(3\)
selected vectors, with \(S\) their label hull,
\(W=L_7\) for Gauss or \(W=W_\lambda\) otherwise.
Their actual support is the span of the
selected physical input vectors. In particular
a literal ghost is zero in these masks, not
assigned a new weight or coordinate.

Apply the support dichotomy at the earliest
proper real clean \(r\). In its first alternative
detect at that physical row, and use \(h_\tau\)
and enough later proper real clean axes.
Its actual original \(F_7\) error vanishes there.
In the second alternative detect at \(\tau\) by
the earlier supported covector, and use only
proper real clean axes. The covector annihilates
the true \(F_7\) error and, since all its actual
support is earlier, gives zero for the physical
forward read. Thus the appropriate scalar
primitive at one of these two distinct receiver
possibilities is zero.

For Gauss and for fixed \(\lambda=0\), two
proper real cleans suffice: the actual proper
receiver (or the earlier pooled one) and the two
later samples give the exact fixed 105- or 60-role
primitive in the
[older scalar results, §2](../dirk14-width-twenty-deficient-twelfth-low-nonplateau-complete/README.md#2-fixed-gauss-and-three-later-gates).
At \(\lambda=0\) the three involved proper labels
are distinct genuine \(H_*\) roots; the literal
weighted origin, if present, is not an input
or receiver. For \(\lambda\ne0\), three proper
real cleans suffice by the same support
dichotomy using three later samples, since the
two resulting scalar primitive equations are
excluded by the
[general actual-mask scalar proof, §4](../dirk14-width-twenty-low-nineteen-fourth-double-rank-one-moving-q-visible-complete/README.md).
The only remaining allocation is therefore moving
non-Gauss with the weighted literal origin and
exactly two proper real cleans. A non-Gauss
literal ghost would give at least three proper
real cleans, and was already covered.

## 4. The exact paired read in the remaining moving allocation

Let the two real proper cleans be \(r,a\) with
physical indices \(i_r<i_a\), and the literal weighted
origin before them.
Use \(B^\sharp=X(X-r)(X-a)(X-\tau)\) in (1).
Then \(B^\sharp P\) is orthogonal to \(\mathcal P_5\)
of degree at most eight, and the common non-Gauss
ratio at two distinct proper zeros gives
\(B^\sharp P=\kappa M\) with \(\kappa\ne0\).

The support dichotomy at the real \(r\) already
gives the true forward primitive from a receiver
\(r_*\): either \(r_*=r\) with later proper samples
\(a,\tau\), or \(r_*=\tau\) with later real samples
\(r,a\). Its model is \(M\) divided by the factors
of the two other proper labels, and its primitive
vanishes at \(r_*\).

Apply the dichotomy now at the physical real
clean \(a\) to choose a latest read. For any
numerical last label \(t_*\) in this step, the
original signed input is
\[
                            (C-t_*I)[b\odot P(c)-b\odot v].
 \tag{4}
\]
Its scalar profile has degree at most five;
the signed mark is in \(M_5\) by clock advance
from \(b\odot v\in M_4\). Its scalar reflected
primitive error and the actual transpose advance
of the mark are in \(M_6\), with true degree budget
\(5+8=6+7=13\). Its support outside the core is
only on the actual cleans.

If \(b|_{J_a}\in\operatorname{span}(u|_{J_a})\),
take \(t_*=a\). The actual origin and \(r\) are
earlier, the self contribution is killed by
\(C-aI\), and the core contribution to the
transpose read is
\((\tau-a)(A^{\mathsf T}(b\odot m_\tau))_{i_a}=0\)
by (2)–(3). The true \(E_7\) clean axis there
kills the reflected error, with nonzero ordinary
weight. Otherwise take \(t_*=\tau\), and choose a
true \(h_\tau\in E_7\) supported strictly after
the real \(a\), of nonzero ordinary mass. The
factor \(C-\tau I\) kills every core row in (4).
Hence the actual transpose read paired with this
\(h_\tau\) is zero by support, and its mass gives
the scalar reverse primitive at \(\tau\).
This local reverse vector need not be the one
used in the earlier forward experiment; the
receiver label is the same actual fibre.

In both cases \(\int_{t_*}^1(X-t_*)P(X)\,dX=0\).
The selected \(r_*,t_*\) are distinct: if the
first read was at \(\tau\), proportionality on
\(J_r\) holds, and \(J_a\subset J_r\) preserves
it, forcing \(t_*=a\). Otherwise the first read
was the real \(r\), preceding the real \(a\)
and the chosen local input support. Let \(a_*\)
be the other proper label. Then, using
\(M=X(X-r_*)Q_{r_*}/L_7(r_*)\) as in the
[older paired scalar gate, §3](../dirk14-width-twenty-deficient-twelfth-low-nonplateau-complete/README.md#3-the-last-origin-clean-case),
the actual two vanishing primitives are exactly
its equations (3) and (4), up to nonzero factors.
In particular \((X-t_*)P=\kappa Q_{r_*}/
[L_7(r_*)(X-a_*)]\), and all three proper labels
are distinct pencil roots with
\(H_*(r_*)=\lambda L_7(r_*)\ne0\).
This is impossible by the fixed scalar gate,
without any old tableau rank or support import.

Thus the proper collinear branch is excluded.
This strengthens the two-raw and class-pair
exclusions without imposing a constant
\(m_\tau\), a single actual detector on the
core, or any assumed order of its raw clocks.
The proper branch with independent \(q|_\tau\)
is not decided. No arithmetic replay or
unrestricted stage-count claim is made.
