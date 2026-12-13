# Two early and two late core raws in a product-live Gauss DIRK14 leaf

**Exact necessary result.** Use the original real width-twenty
order-fourteen two-clean Gauss scope of the
[successive pure gain](../dirk14-width-twenty-low-nineteen-fourth-double-rank-one-moving-q-hidden-proper-gauss-successive-pure-gain/README.md).
In particular the true tuple is
\((e_6,\ldots,e_{12})=(12,14,15,16,18,19,20)\), \(f_5=3\),
\(U=\mathbb Ru\) is a proper forward single-clock invariant
adjoint line at \(\tau\), \(q\notin U\) generates \(M_2\),
\(q_\tau,u\) are independent, and the ordinary discrepancy mass
\(K\) and signed core pool \(Q_\tau\) are nonzero. The cubic is
hidden on the twelve distinct off-core signed raws \(H\) and
is supported at the one actual unweighted source \(s\).
There are four core raws apart from this source (exclude \(s\)
from this count only when it is core-supported). This is a
count in the original tableau, not a physical deletion.

Let \(a,t\) be the real cleans in physical order \(i_a<i_t\).
With the original quartic \(v\) and its actual \(H\)-trace
\(P\), let \(m=(P(c)-v)|_\tau\) extended by zero, clearing
its source coordinate by the pure axis \(e_s\) if necessary.
Put \(\sigma=P(\tau)\ne0\), \(n_0=m^{\odot2}-\sigma m\).
Assume specifically
\[
        q_\tau\odot m=0,\qquad n_0\ne0,\qquad
                              u^\top(v\odot n_0)\ne0 .
\]
Then the four counted core raws consist of two ordinary
unweighted \(q\)-zero peers strictly before \(i_a\), and
two raws strictly after \(i_t\): the sole \(q\)-live raw
\(j\), and a weighted \(q\)-zero raw \(k\) with \(m_k=\sigma\).
Only \(k\) is weighted and \(m\)-active. At least four
actual \(H\) raws are strictly after \(i_t\), so \(i_t\le14\).
The raw \(k\) is not terminal. These are support constraints,
not an exclusion. In particular the zero-\(n_0\) and the
zero-product reverse-escape leaves are separate.

## 1. The original local pairing and amplitudes

Use \(B_3P=\kappa L_7\) from the
[fixed-clean proof](../dirk14-width-twenty-low-nineteen-fourth-double-rank-one-moving-q-hidden-proper-fixed-clean-cuts/README.md),
where \(B_3=(X-a)(X-t)(X-\tau)\) and \(\kappa\ne0\).
The roots are proper and distinct, and \(\sigma\ne0\).
The ordinary mass \(K=b^\top m\) is unchanged by source
clearing. Since \(m\in E_7\) and \(v\in F_4\), the original
\(7+4\) pairing is \(b^\top(m\odot v)=0\).
Pointwise on the actual core,
\(m\odot v=\sigma m-m^{\odot2}\), including the cleared
zero coordinate. This proves
\(b^\top m^{\odot2}=\sigma K\) in the stated normalization.

The genuine global square \((P(c)-v)^{\odot2}\in E_8\)
is zero on \(H\); its restrictions to the core are
annihilated by \(u,q_\tau\) because both kill the global
square and \(q\) has no other off-core support.
Clearing a zero-\(u,q\) source coordinate preserves these
tests. Thus the actual \(m^{\odot2}\) lies in the localized
\(E_7\) space, and \(n_0\) belongs to its pure grade-six
ordinary-mass kernel by the
[larger-core local flags](../dirk14-width-twenty-low-nineteen-fourth-double-rank-one-moving-q-hidden-proper-independent-large-core-cuts/README.md).
This kernel, after clearing a possible core \(e_s\), has
rank one. In particular \(b\odot n_0\in M_6\) by
\(6+7=13\), and it is supported only at \(\tau\).
The polynomial coefficient in \(U+q\mathcal P_4(C)\)
vanishes at the twelve \(H\) labels, so
\(b\odot n_0\in U\).

The actual \(u\) kills \(1,m,m^{\odot2}\). On the four
counted raws
\(u^\top(v\odot n_0)=-u^\top m^{\odot3}\).
If at most three distinct amplitudes occur there, the cubic
is a quadratic on these amplitudes, contrary to the
nonzero test. Because \(q_\tau\odot m=0\) and \(Q_\tau\ne0\),
there is exactly one zero amplitude, at the sole
\(q\)-live raw \(j\). Write \(D\) for the other three raws.

If \(u_j=0\), then \(u\) is supported on \(D\) and \(q|_D=0\).
If the ordinary mass on \(D\) is nonzero this is the
[restricted-pooling exclusion](../dirk14-width-twenty-low-nineteen-fourth-double-rank-one-moving-q-hidden-proper-restricted-support-cuts/README.md#1-a-true-restricted-support-pooling-lemma).
If that mass is zero, the actual indicator \(1_D\) is
\(u,q_\tau\)-annihilated and ordinary mass-zero. It
spans the cleared pure local line. Then \(n_0\) is
constant on \(D\), which would make
\(m_i(m_i-\sigma)\) constant for three distinct \(m_i\).
This is impossible. Thus \(u_j\ne0\). Since
\((b\odot n_0)_j=0\), line membership now gives
\(b\odot n_0=0\) pointwise. The entire nonzero mass \(K\)
is therefore at the unique raw \(k\in D\) with
\(m_k=\sigma,\ b_k\ne0\); uniqueness uses the three
distinct nonzero amplitudes on \(D\). Moreover \(u_k\ne0\)
by the larger-core weighted joint-zero exclusion.
The other two raws \(e,p\in D\) are both unweighted,
and \(n_0\) is supported exactly on them.

## 2. Actual early and late reads

The fixed-clean reverse identity at the actual latest
clean has nonzero ordinary left side:
\[
 b_{i_t}\int_t^1(X-t)P
  =(\tau-t)\sum_{i>i_t,\ c_i=\tau}A_{i,i_t}b_i m_i\ne0 .
\]
It applies with the original \(b\odot m\); the source
clearing makes no difference to this covector. Thus
\(k>i_t\) and \(A_{k,i_t}\ne0\).

For the early read take \(Q=X(X-a)\) and the true
grade-six input \(Q(C)(P(c)-v)\), clearing its source
coordinate by the genuine pure \(e_s\) independently
of whether the source is core or exterior. Its scalar
model is \(QP\) and its pure correction has grade at
most six. It vanishes on \(H\), the literal ghost, and
the first real clean; the other real clean is later.
Its actual causal advance at \(i_a\) is therefore
\[
                    \tau(\tau-a)(A m)_{i_a}=(J[QP])(a),
\]
since the grade-seven pure primitive error vanishes at
that original clean. This primitive is nonzero. At a
place over seven of the Gauss splitting field, center
at \(Y=2X-1\); all Gauss roots reduce to zero, as in the
successive-gain proof. Up to nonzero scaling the
integrand is a monic sextic
\((1+Y)(Y-(2a-1))P_{\rm mon}(Y)\), where \(P_{\rm mon}\)
is the centered monic complementary quartic. On the
interval from \(-1\) to \(2a-1\) the degree-six term
has the unique primitive denominator divisible by
seven and a unit endpoint difference. This proves
\((A m)_{i_a}\ne0\).

The only possible contributions there are from \(e,p\),
as \(m_j=0\) and \(k\) is later. Both must actually
contribute: \(A n_0\in F_7\) has zero value at \(i_a\),
and \(n_0\) is nonzero at both \(e,p\), so one nonzero
tap alone is impossible. Thus \(e,p<i_a\).
Now \((A^{\mathsf T}u)_{i_t}=0\) by the original
\(M_4\to M_5\) advance and clean support. The nonzero
term \(u_k A_{k,i_t}\) requires cancellation from
\(j>i_t\) with \(A_{j,i_t}\ne0\); the early pair gives
nothing by causality and a possible source has \(u_s=0\).

For \(\ell=0,1,2,3\), the exact advances
\(A^{\mathsf T} C^\ell q\in M_{3+\ell}\) vanish at the
clean \(i_t\). Thus the signed moments of the actual
column there annihilate powers through degree three.
If at most three \(H\) raws followed \(i_t\), test the
polynomial hull of their distinct labels. It is zero
on those raws and nonzero at \(\tau\), contradicting
the sole nonzero core contribution \(q_j A_{j,i_t}\).
Thus there are at least four actual later \(H\) raws
in addition to \(k,j\), giving \(i_t\le14\).

Finally the
[actual adjoint definitions](../dirk14-width-twenty-original-terminal-rank-ingress/README.md#1-what-the-original-last-row-operation-does-and-does-not-buy)
in forward coordinates give
\[
 D_1=A^{\mathsf T}b-(1-c)\odot b=0,\qquad
 D_2=A^{\mathsf T}((1-c)\odot b)
                     -(1-c)^{\odot2}\odot b/2\in\mathbb Rq .
\]
The zero in \(D_1\) is original by full \(E_{12}\).
If \(k\) were terminal, \(b_k\ne0\) would give its
diagonal \(1-\tau\) by \(D_1\), then its \(D_2\)
coordinate \(b_k(1-\tau)^2/2\ne0\) despite \(q_k=0\).
In fact \(D_1,D_2\) at \(k\) give
\(\sum_{i>k}b_i A_{i,k}(c_i-\tau)=b_k(1-\tau)^2/2\),
so at least one actual weighted \(H\) raw follows \(k\).
There is no asserted pure or signed detector at a
virtual scalar \(\tau\) row, and no arithmetic was run.
