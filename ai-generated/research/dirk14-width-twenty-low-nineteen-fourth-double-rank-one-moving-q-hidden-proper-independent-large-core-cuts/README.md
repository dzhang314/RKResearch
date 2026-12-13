# Local count and selector cuts for the larger independent proper DIRK14 core

**Exact scope.** Retain the original real ordinary
order-fourteen width-twenty hidden moving-\(q\) chart
of the [independent small-core proof](../dirk14-width-twenty-low-nineteen-fourth-double-rank-one-moving-q-hidden-proper-independent-small-core/README.md):
\((e_6,\ldots,e_{12})=(12,14,15,16,18,19,20)\), \(f_5=3\),
maximal invariant \(U=\mathbb R u\) at one forward
clock \(\tau\ne0,1\), true \(M_2=\mathbb Rq\) with
\(q\notin U\), and \(g|_H=0\) on the off-core \(q\)
support \(H\). The local \(q_\tau=q|_\tau\) is
independent of \(u\). We use its remaining nonzero
signed pool \(Q_\tau=\sum_{c_i=\tau}q_i\ne0\),
nonzero ordinary discrepancy mass \(K\), and at
least four actual core raws. This note gives the
exact width census and two further scoped exclusions.
It does not settle the larger independent case.

## 1. Actual residual counts and local square flags

Write \(N=|\{i:c_i=\tau\}|\), \(h=|H|\), \(n\) for
the number of actual ordinary weighted exterior
raws off \(\tau\) with \(q_i=0\) (real cleans),
\(k_0\) for the number of unweighted off-core
\(q\)-zero axes other than literally first, and
\(\epsilon\) for the possible unweighted exterior
literal ghost. These are disjoint physical counts
with \(h+N+n+k_0+\epsilon=20\).
By the
[hidden local-rank result](../dirk14-width-twenty-low-nineteen-fourth-double-rank-one-moving-q-hidden-local-rank/README.md)
there are at least twelve live off-core signed
labels since \(Q_\tau\ne0\), \(|H|\le13\), and at
most one doubled \(H\) label. Thus \(h=12\) consists
of twelve singleton live labels, and \(h=13\) means
thirteen singleton labels or twelve labels with
one doubled raw pair still having a live pool.

There are at least two real cleans. If exactly two,
the augmented clean hull including \(\tau\) times
\(P\) is proportional to \(L_7\) by the original
mass cubature through degree nine, as in the
[proper pair proof, §1](../dirk14-width-twenty-low-nineteen-fourth-double-rank-one-moving-q-hidden-proper-pair-core-complete/README.md).
Hence both cleans and \(\tau\) are proper Gauss,
\(P(0)\ne0\), and the literal first is a separate
unweighted exterior ghost: a raw of \(H\) would
have \(P(0)=v_1=0\), and neither the core nor a
clean is at zero in that case. Thus \(n=2\) forces
\(\epsilon=1\).
Four proper real cleans already contradict the
[actual-axis mask proof, §§2–4](../dirk14-width-twenty-low-nineteen-fourth-double-rank-one-moving-q-visible-complete/README.md);
its filter construction uses the true rank-seven
\(B_*\) bank and exterior flags, not visibility
of \(g\). Thus \(n\le4\) and \(n=4\) requires
the actual weighted literal origin (non-Gauss).

It follows that \(N=4\) or \(5\), with the
following exact accounting. The alternatives
listed here are necessary layouts, not feasible
tableaux.

* If \((N,h)=(5,12)\) or \((4,13)\), then
  \((n,\epsilon,k_0)=(2,1,0)\) or \((3,0,0)\).
* If \((N,h)=(4,12)\), then
  \((n,\epsilon,k_0)=(2,1,1),(3,1,0),(3,0,1)\)
  or \((4,0,0)\); in the last case the literal
  origin is weighted as just stated.
There are no other \(N,h\).
Whenever \(k_0=0\), \(g\) must be supported on
the actual core: it is zero on \(H\), the
weighted exterior rows and the literal first,
and is nonzero at the first proper stage.
For \(k_0=1\), allow \(g\) on the core or the
external unweighted axis, as in the hidden
local-rank result.

Write \(\mathcal T=\{i:c_i=\tau\}\) and
\(V_\tau=E_7\cap\{x:\operatorname{supp}x\subset\mathcal T\}\).
This is the annihilator on the actual fibre of
\(\operatorname{span}(u,q_\tau)\), of rank \(N-2\).
Its ordinary mass kernel is precisely its
clock-local pure \(F_6\) space, of rank \(N-3\):
\(K\ne0\) makes the mass functional nonzero;
a zero-mass local \(E_7\) model is a multiple
of \(L_7\) by the grade-six Gram, vanishing at
the literal first outside proper \(\tau\);
the true \(F_7\) clock-exit kernel then drops
that pure local field to \(F_6\).
This uses the
[original exterior flags, §2](../dirk14-width-twenty-low-nineteen-fourth-double-rank-one-moving-q-visible-exterior-cut/README.md#2-shared-forward-flags-and-the-genuine-exterior-axes).

Let \(m=m_\tau=(P(c)-v)|_\tau\) as in the mass
proof. Its square is in \(V_\tau\): the global
square of \(P(c)-v\) belongs to \(E_8\), is zero
on \(H\), and is annihilated by \(u,q\) before
and after localizing to \(\tau\), so the local
square annihilates \(M_6\). If \(\sigma\) is
the true scalar model of \(m\) evaluated at
\(\tau\), then
\(b^{\mathsf T}m^{\odot2}=K\sigma\).
Indeed \(b\odot m\) kills \(F_6\) by \(7+6=13\)
and kills \(CF_6\) by clock locality, hence
kills \(F_7=F_6+CF_6\) of the true model of
\(m\). Thus \(m^{\odot2}-\sigma m\) belongs
to the clock-local \(F_6\) mass kernel.
In the \(N=4,\ g\)-core case this kernel is
the line of \(g\). The true \(g^{\odot2}\in F_6\)
is also in that line, so \(g\) is a scaled
actual indicator of its support, which has
zero ordinary weight pointwise by \(b\odot g=0\).
In the same case
\(b_i m_i(m_i-\sigma)=0\) on every core raw,
and \(\sigma\ne0\) by \(K\ne0\).
No assertion of a physical detector is made
from this square identity alone.

## 2. Any actually weighted joint-zero core axis is impossible

Suppose an actual core row \(j\) has
\(u_j=q_j=0\) but \(b_j\ne0\). The true
\(M_6=U\oplus q\mathcal P_4(C)\) gives
\(e_j\in E_7\). Then \(F_6(j)=0\) by the
\(7+6=13\) ordinary pairing with this axis,
and \(F_7(j)=0\) by the clock exit.
Thus this particular original row is a
valid proper scalar detector at \(\tau\).

The core contrast has the exact full physical
covector identity
\[
                          b\odot m=K e_j+\alpha u .
 \tag{1}
\]
For any actual \(x=p(c)+f\in E_6\), the
\(7+6=13\) pairing kills the \(f\) read of
\(b\odot m\); its scalar read is \(Kp(\tau)\).
Also \(x_j=p(\tau)\) since \(F_6(j)=0\).
Hence the difference in (1) is in \(M_7\);
clock locality then makes it annihilate
\(CE_6\) as well. Since \(E_7=E_6+CE_6\),
it lies in \(M_6\), and its supported
cyclic coefficient of degree at most four
must be zero on the at least twelve
distinct \(H\) labels. This proves (1) with
no residual \(q_\tau\) term.

Use exactly the genuine singleton \(e_j\)
as the proper \(\tau\) sample. Its mass is
nonzero for the original hyperplane and
forward masks. The original spectral
roots for \(\tau\) are those of the mass
proof. The proper-sample forward scalar
gates from the
[pair proof, §2](../dirk14-width-twenty-low-nineteen-fourth-double-rank-one-moving-q-hidden-proper-pair-core-complete/README.md)
therefore apply, ordering this one sample
at its actual detecting row. For the last
moving weighted-origin case, use its
original reverse input \((C-t)(b\odot P-b\odot v)\),
with the degree-five scalar part, signed
mark in \(M_5\), and \(M_6\) error at the
\(E_7\) receiver.
If effective latest \(t\) is a real clean
after \(j\), its core contribution is zero
by (1): \(A_{j,i_t}=0\) by causality and
\((A^{\mathsf T}u)_{i_t}=0\) since the real
clean is off the true support of \(M_5\).
If \(t=\tau\), the factor \(C-tI\) kills the
entire original core, and \(e_j\) lies
physically after all the other samples.
Its actual reverse read is zero with
nonzero ordinary weight.
Thus the paired reverse gate also applies.
The original extra core rows were not
deleted, and their reverse effects are
removed only by the proved relation (1).
This excludes such a weighted singleton.

## 3. Four core raws, core \(g\), and \(u\) supported where \(q_\tau\) is nonzero

Suppose \(N=4\), \(g\) is core-supported, and
\(\operatorname{supp}u\subset L\), where
\(L=\{i\in\mathcal T:q_i\ne0\}\).
Let \(D_0=\mathcal T\setminus L\).
It is nonempty: otherwise the local diagonal
multiplication by \(q_\tau\) is invertible,
and both \(q\odot g\in U\) and
\(q_\tau\odot m\in U\) would put \(g,m\)
in one line, contrary to their different
ordinary masses. These two pointwise
identities are the genuine signed cubic
mark and the genuine \(q_\tau\)-discrepancy
mark of the earlier hidden proofs.

Every \(D_0\) raw has \(u_i=q_i=0\);
§2 therefore forces all their ordinary
weights to be zero. The independent
\(u,q_\tau\) are supported on \(L\).
Consequently the restriction \(m_L\)
extended by zero still lies in the true
\(V_\tau\), with its entire nonzero mass
\(K\). The subspace of \(V_\tau\) supported
on \(L\) has rank \(|L|-2\), by the
independence on that actual set.
Nonzero mass requires \(|L|\ge3\);
\(D_0\ne\varnothing\) makes \(|L|=3\) and
that subspace a line. Restricting the
actual \(m^{\odot2}\in V_\tau\) to \(L\)
also gives a true vector of this line:
the two defining local covectors have
no support outside \(L\). Thus
\((m_L)^{\odot2}\) is proportional to
\(m_L\), so \(m_L=\rho e_S\) for a
nonempty actual subset \(S\subset L\)
and \(\rho\ne0\).
It cannot be a singleton since every
\(q_i\) on \(L\) is nonzero; it cannot
be all three since \(Q_\tau\ne0\).
It is therefore an actual pair.

The pointwise \(q_\tau\odot m\in U\)
is nonzero and supported exactly on
this pair. Hence \(u\) is supported
exactly on the pair, and the two
original \(E_9\) traces agree. Its true
selector \(e_S\in E_7\) has mass
\(K/\rho\ne0\). Therefore both members
have true \(F_6,F_7\) zero via the
weighted pairing and clock exit.
The physical core contrast \(b\odot m\)
has no entries outside this pair,
since the \(D_0\) raws are ordinarily
unweighted and \(m_L\) is zero at the
unused live raw. The forward and
reverse proper-pair arguments
therefore apply exactly: if the last
real clean crosses the pair's two
positions, \(A^{\mathsf T}u\) pays the
actual equal column taps and their
causal zero; if last is \(\tau\), the
factor \(C-\tau I\) kills all core
entries and the actual pair selector
tests the reverse primitive.
No conclusion depends on identifying
the other core raws as equivalent.

If instead \(N=4\), \(g\) is core-supported and
some \(u\)-support lies where \(q_\tau=0\),
the same original \(q\)-marks force both
\(m\) and \(g\) supported in that \(q\)-zero
set, as their images in the line \(U\)
must vanish at the indicated coordinate.
They are independent there by their
different ordinary masses. The actual
constraint from \(u\) on that set is
nonzero, so it contains at least three
raws; \(Q_\tau\ne0\) then leaves precisely
three \(q\)-zero raws and one \(q\)-live
raw. This is a necessary form, not an
exclusion. The external \(g\) and
five-raw allocations likewise are not
excluded by §3. No computation or
unrestricted stage-count claim is made.
