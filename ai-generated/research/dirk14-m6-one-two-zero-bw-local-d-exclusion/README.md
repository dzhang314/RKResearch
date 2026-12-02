# Original real DIRK14 M6 (1,2): zero ordinary head pools cannot have a local cubic adjoint

**Scope.** No real ordinary lower-triangular order-14 RK tableau
on 19 actual stages in the original full-eleven \(M_6\) gain
\(E_7\to E_8\) has invariant-core dimensions \((k,z)=(1,2)\),
a nonzero numerical \(q\) pool, all numerical \(bw\) pools zero,
and \(0\ne d\in U_r\) for the actual cubic adjoint. Both actual
fifth ranks are included. This does not exclude a nonlocal
cubic (which lies outside \(U_r\)), live ordinary-head pools,
or all width-19 tableaux.

Use the [true original M6 flags](../dirk14-m6-original-low-core-exits/README.md)
and the [one-two Gram reduction](../dirk14-m6-one-two-live-q-gram-single-exception/README.md)
§3. Here the raw numerical ordinary pools are the eight fixed
positive Lobatto weights on \(\Lambda=\{0,1\}\cup D^{-1}(0)\),
\(D=L'_7/56\). This comes from the original signed weights,
not from positivity of the separate physical entries. In
particular a zero-sum nongrid raw weight block before quotient
is still allowed.

## 1. The actual affine or constant line and removal of every nongrid weight block

In the original reverse chronology, write \(Y=1-C\), \(N\) for
the reversed \(A^{\mathsf T}\), and \(v\) for the reversed
ordinary weight column. A line in real \(U_r\) is clock-local,
so \(U_r=\mathbb R d\) is supported at one numerical label.
The true \(D_2,D_3\) definitions are
\[
  N(Yv)=Y^2v/2,\qquad d=N(Y^2 v)-Y^3 v/3 .
\]
Take the first physical coordinate \(i\) with \(y_i v_i\ne0\),
which exists by the genuine scalar moments. All earlier entries
of \(d\) vanish by causality; at \(i\) the actual diagonal is
\(s/2\) where \(s=y_i\ne0\), and \(d_i=s^3v_i/6\ne0\).
This is the original first cubic pivot and fixes the support
clock \(s\) of \(d\), not necessarily a fixed numeric node.

By the actual rank and backward cap,
\(M_4=\mathbb Rd+\mathbb Rr\) with \(r=qL(Y)\) for an
affine-or-constant nonzero polynomial \(L\); a \(d\) component
can be subtracted inside the actual \(M_4\). The \(Y\)-images
give \(M_5=\mathbb Rd+r\mathcal P_1\) by dimension. Indeed
\(qL(Y)\) and \(YqL(Y)\) are independent modulo \(\mathbb Rd\)
on the many original other \(q\)-support labels, and both
live in true \(M_5\). This does not make \(L\) constant or
identify the full \(M_6\) with these lower bands.

Use the causal same-clock projection \(Qf=(f_i/d_i)d\),
then retain the other coordinates of \(I-Q\) by \(\pi\), and
let \(E\) insert zero at \(i\). Thus \(E\pi=I-Q\),
\(\pi E=I\), and \(N'=\pi NE\) is lower triangular.
A kept row uses its own raw history and at most the earlier
raw \(i\)-history. This is a signed linear quotient for the
tested reverse quantities, not deletion of any original RK
stage. It commutes with clocks and removes
\[
                 Q(vp(Y))=\kappa p(s)d,\quad
                    \kappa=v_i/d_i .
\]
Set \(\beta=\pi v\). The original terminal equation multiplied
by \(b\) puts \(b|_t\) in local \(U_r\) at every off-grid
forward label \(t\), because \(G(t)\ne0\) there,
\(bU_f\subset U_r\) and \(bw\in U_r\). These relations were
proved in the zero-ordinary-head Gram reduction without
\(f_5\) saturation. All such raw sources disappear under \(\pi\),
even if they were the first chronological raw nonzero source.
At forward clock \(1\), the same identity gives
\(b|_1-b_s e_s\in U_r|_1\); this local core is zero since
\(s\ne0\) in reverse. Thus no additional numerical inverse-zero
weight is needed. In any event anchored inputs vanish there.
At every fixed numerical label \(\beta\) has nonzero pooled
weight: subtraction of \(Q\) preserves all same-clock sums
and the removed entry of \(I-Q\) is exactly zero.

Apply the invertible causal same-clock shear to \(\beta\):
each later \(\beta\) entry at a label is cleared by the first
physical nonzero one there. Conjugate \(N'\) and replace
\(\pi,E\) consistently. Only the existence of a nonzero
retained entry at each fixed label is used after the shear,
not preservation of sums by the shear. There are exactly
seven distinct nonzero weighted reverse clocks: the six
fixed proper \(D\)-roots (reflection preserves \(D\)) plus
numeric \(1\), in any actual chronological order.

## 2. True low payments after the sole cubic quotient

Write \(X=Y/s\) on retained rows, \(T=N'/s\), and
\(R=(\kappa/s)\pi Nd\). The exact two raw mates above give
\[
       T(\beta x)=\beta x^2/2-R,\qquad
       T(\beta x^2)=\beta x^3/3-R .
\]
If \(R=0\), the first retained nonzero weighted inverse clock
would force one diagonal to be both \(x/2\) and \(x/3\).
Thus \(R\ne0\) and it spans \(\pi M_4\). Since
\(\pi M_5=R\mathcal P_1\), the true primitive errors and the
actual advance \(Nd\in M_4, Nr\in M_5\) give
\[
\begin{array}{lll}
 T(\beta p)-\beta Jp\in\mathbb RR&\text{for }\deg p\le3,\\
 T(\beta p)-\beta Jp\in R\mathcal P_1&\text{for }\deg p\le4,&
 TR\in R\mathcal P_1 .
\end{array}
\]
Here \(Jp(x)=\int_0^x p(t)\,dt\). Before projection the true
ordinary scalar primitive discrepancy of input degree \(j\)
belongs to \(M_{j+1}\) by order-14 integration by parts.
The compensating error is \(-\kappa p(s)\pi Nd\), always
in the same projected \(M_4\) line. Likewise the zero-insertion
difference when lifting a head vector is in \(\mathbb Rd\),
so its advance is in \(M_4\); the shear changes no cap.
For \(\deg p\le3\), the actual commutator
\(K_T=XT-TX-T^2\) on \(\beta p\) therefore belongs to
\(R\mathcal P_1\): both \(xp,Jp\) cost at most four and
\(xJ-Jx=J^2\). No \(E_8\) equality, grade-five saturation,
additional ghost axis or fourth head advance is used.

## 3. First three weighted debuts and fixed contradiction

For clarity the transfer of the
[fixed three-debut gate](../dirk14-m6-two-two-saturated-zero-pool-reverse-cubic-exclusion/README.md)
is as follows. Let \(a,b,z\) be the three earlier distinct
nonzero weighted clocks in the compensated order, in the
scaled variable. These are actual marked rows. At \(a\)
the two mates imply
\[
 R_a/\beta_a=a^3/(6(a-1)),\qquad
 T_{aa}=a(2a-3)/(6(a-1)),
\]
so \(a\ne1\) in the scaled clock, with no ban on a literal
unscaled clock. They also calibrate the coefficient of \(R\)
in \(T(\beta x^3)-\beta x^4/4\) to \(a(a-3)/2\).
On rows before \(a\), \(R=0\); between \(a\) and \(b\)
the two mates and \(\beta x^2=a\beta x\) on the prefix
give \(R=0\) except the weighted \(a\)-row.

Take \(p=x(x-a)(x-b)\). Its exact discrepancy is
\(L_0 R\) with \(L_0=(a-1)(a/2-b)\), and its physical
input is zero through \(b\). If \(L_0=0\) then \(b=a/2\),
while the actual primitive at \(b\) would give
\(Jp(b)=b^3(2a-b)/12=0\), impossible. If \(R_b=0\),
\(TR\in R\mathcal P_1\) kills \((TR)_b\), and the only
earlier nonzero \(R\) is \(R_a\). The tap \(T_{ba}\)
would then vanish; the two scalar mates require the
same diagonal to be \(b/2\) and \(b/3\). Thus both
\(R_a,R_b\ne0\). The commutator at both rows is zero
by the entire causal zero prefix, so its affine head
coefficient vanishes. At \(z\), \(K_T(\beta p)\) equals
\(-T_{zz}^2\beta_z p(z)\); hence the true third diagonal
is zero. Both \(\beta p\) and \(\beta xp\) now have
zero advance through \(z\), including their own diagonal.
Their discrepancies are \(L_0 R\) and an affine times \(R\),
respectively. The three tested columns \(Jp,xJp,J[xp]\)
are therefore dependent at \(a,b,z\): divide only by
the nonzero ordinary entries and the known \(L_0\),
not by \(R_z\).

Their determinant has the nonzero prefactor
\(a^3 b^3 z^2(z-a)(a-b)(z-b)/1440\) multiplying
\(z(a^2+b^2-4ab)+ab(a+b)\). The bracket is homogeneous,
so it must vanish also at the three unscaled physical
weighted debut clocks. But all are distinct labels among
the six fixed proper \(D\)-roots and numeric \(1\).
The exact 105 fixed assignments (210 first-two orders)
have nonzero bracket. Each real label choice is included:
the six proper roots reduce to distinct roots at each
specified good split prime, the prefactor is checked, and
the extra literal inverse label \(1\) is unchanged.
The reduction is solely of fixed algebraic expressions,
never of a candidate physical clock \(s\) or tableau.

This excludes the entire local-\(d\) zero-ordinary-head
case of the genuine (1,2) gain. The zero-ordinary-head
nonlocal \(d\) branch remains distinct, as does the
one-exception geometry with live \(bw\).

`bash replay.sh` and `bash replay.sh direct` verify
the two original flag sources and independently compute
the bracket or the literal three primitive determinant at
all fixed places. There is no native compiler dependency
or new unrestricted real bound.
