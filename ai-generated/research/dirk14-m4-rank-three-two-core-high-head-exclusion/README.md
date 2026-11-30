# DIRK14 real width 19, M₄ f₅=3: nonzero reverse cores and the two-core quartic identity

**Scoped real exclusion.** Continue the width-19 terminal-one C(2),
full-E₁₁ M₄ chart with \(f_4=2,\ f_5=3,\ z=\dim U_f=2,\ k=\dim U=1\)
or \(2\), and nonzero pooled reverse head \(q\). We exclude the high
support \(r_w\ge9\), and in fact the exact terminal head-polynomial
identity \(G+SP=0\) whenever obtained by the same local square,
regardless of cardinality. Thus \(r_w\le8\) remains (if eight,
the additional forward core clock must itself be a head label).
We make no unrestricted stage-bound claim.

## 1. Transfer the quartic and the first proper clean row

Use the actual forward \(z=2\) canonical bands and the cubic-line
ingress as in the
[anchored quartic proof](../dirk14-m4-rank-three-corefree-anchored-quartic/README.md).
The genuine \(h\) is clock-local. If it has two distinct nonzero
amplitude classes they span \(U_f\) and choose \(\tau\) to be their
clock. Otherwise \(h\) spans one real indicator and take the other
localized \(U_f\) direction at clock \(\tau\), possibly at \(h\)'s
clock. Outside \(\tau\) the only possible core is the literal
single \(h\)-mask. There \(hw=0\) by the same local \(F_9\) scalar
refund in \(D_{10}\): the scalar \(L_5-L_7\) coefficient would
require \((x-1)G\) to divide \((x-t_h)(L_5-L_7)\), impossible
from its six fixed interior roots. The remaining local head
polynomial has degree at most five, and at least six other
head zeros since \(r_w\ge7\) in the general canonical chart.
Thus it has no head component. Orthogonality to the mask
then gives \(hw=0\) outside \(\tau\); no such assertion about
the whole \(\tau\) block is needed.

Normalize the genuine grade-four \(v=Ah\) to \(v=w+u\),
\(u\in U_f\), using the \(z=2\) grade-four head cap and the
nonzero head component from the cubic-line proof.
Its terminal-zero \(F_8\) square is \(v^2=wP(c)+u'\),
\(u'\in U_f,\ \deg P\le4\). Off \(\tau\) and the \(h\)-mask
the head is either zero or \(P(c)\), and on the \(h\)-mask
it is zero. The terminal identity \(e_s=G(c)+u_s+wS(c)\)
therefore gives \(G+SP=0\) at every off-\(\tau\) head label.
Here \(G=xD,\ \deg S\le3\). Eight such labels suffice
for the polynomial identity, since its degree is at most
seven; in particular \(r_w\ge9\) suffices. From now on
assume just that identity. It makes \(P\mid G\) of degree
exactly four, and we take its monic normalization.

As in the anchored packet set \(R=P(c)-v-\alpha h\)
of true grade four, clearing the one separate \(h\)-mask
if outside \(\tau\), and \(\Theta=(C-\tau)R\) of grade
five, model \(Q=(x-\tau)P\). Off \(\tau\) the numerical
support of \(R\) is clean rows only, with their actual value
\(P(c)\). The true \(\Theta\) is entirely clean, at fixed
Lobatto labels. The earlier two anchored primitive reads
exclude \(P(0)=0\) or \(\tau=0\) unchanged: they concern the
first literal nonzero proper clean pivot and their errors
vanish individually on every clean row. The same grade-six
correction of \(R\) by its \(\tau\)-localized \(U_f\)
part excludes \(S(\tau)\ne0,\ \tau\ne1\), exactly as in
the [omitted-clock proof](../dirk14-m4-rank-three-corefree-omitted-clock/README.md):
there \(P(c)-w=u_s/S(\tau)\) on the whole block, so
\(R\) there really is a core vector. The relation
\((C-\tau)\Psi=\Theta\) then refunds both \(C\Psi,C^2\Psi\)
to grade six, yielding the fixed nonzero quartic contact.
Nothing in those forward tests needs single physical
representatives for a clean clock.

If \(\tau=1\), \(\Theta\) is supported on the clean origin
and both omitted interior \(D\)-roots, all present with exact
positive ordinary pooled weights from the scalar reads of
\(\Theta\). Their true \(q\)-pools are zero by its scalar
\(E_7\) multipliers and Vandermonde. A clean class here simply
means the rows at a given clock with \(w=U_f=0\); off \(\tau\)
its indicator belongs to \(D_\infty=\operatorname{Ann}U\),
by \(C\)-local interpolation in \(1,w,h\).
Take the latest of the earliest physical representatives of
the two proper clean classes, at \(a\). For the grade-six
weighted input \(b(C-a)\Theta\), move each weighted **input
row** to its own earliest representative at its same pooled
ordinary coefficient. This changes the actual reverse output
only by \(A^\top U\subset M_7^0=U+q\mathcal P_{5-k}\)
(as justified below). The new reverse output has zero total
on the \(a\) class by causal ordering, since the \(a\) input
coefficient is zero and every retained input row is literally
earlier. The residual \(U\) and \(q\) pair to zero on that
class, so its nonzero ordinary pool forces
\(J_1[(x-a)(x-1)P](a)=0\).
The fixed reflected quartic contact excludes it.
This is why the last *earliest* representative, not a
choice of arbitrary last weighted copy, suffices.

We are left with \(\tau\) at one of the two omitted
proper \(D\)-roots of \(P\), with \(a\) the other.
Then \(Q\) is the fixed monic quintic omitting \(a\),
\(\Theta\) is supported on clean \(0,a,1\),
and these three class pools of \(b,q\) are respectively
\(\beta_r,0\) through their true scalar moment tests.
Let \(i_a\) be the earliest actual clean \(a\) row.
The true \(F=A(C\Theta)\) has model \(T=J[xQ]\), with
error in \(F_7=U_f+w\mathcal P_3\), and vanishes strictly
before \(i_a\). Its values on all proper clean rows
are the corresponding \(T\)'s, all nonzero by the fixed
quintic contacts. Thus \(i_a\) is strictly before every
other proper clean row and its individual diagonal is
\(T(a)/(aQ(a))\ne0\).
The literal \(K_A(C\Theta)\) is \(F_8\), with strict
earlier zeros and its literal nonzero first-pivot value
\(-A_{i_ai_a}^2 aQ(a)\).
Normalize by its nonzero \(F_8\) scalar coefficient:
the resulting vector \(K\) has scalar term \(H=L_6+L_7\)
and other terms \(U_f+w\mathcal P_4\).

## 2. Paid earliest-row reverse and local later tests

For any \(u_0\in U\subset \operatorname{Ann}E_7\),
\(A^\top u_0\in M_7\) because \(A E_6\subset E_7\).
It has zero terminal coordinate by the literal \(A e_s=0\).
Hence the actual weighted grade-six reverse read of
\(b(1-C)\Theta\), with scalar \(S_1=J_1[(1-x)Q]\),
is \(b S_1+U+qR_5\), \(\deg R_5\le5-k\).
Replacing input weights at the clean 0 and \(a\) classes
by their pooled weights at earliest real representatives
preserves exactly this shape: the removed covector kills
\(D_\infty\), so lies in \(U\), and its advance is in
\(M_7^0\) as just proved. The earliest origin row is
literally zero. The resulting row is a nonzero multiple
of \(e_{i_a}^\top A\) and annihilates every later-supported
physical vector. It is not assumed that the quotient
preserves \(A\) on arbitrary classes. We will pair this
earliest row with both local late vectors at \(\tau\).

For a localized \(u_0\in U_f\), its weighted row \(bu_0\)
belongs to \(M_6=U+q\mathcal P_{4-k}\) and is local.
A nonzero head multiplier would need zeros at the other
at least \(6-k\) supported \(q\) labels, so \(bu_0\in U\).
Thus \(b\) annihilates \(U_f\), while \(q\) already does,
including within each local block. The weighted
\(bv\in U+q B_2(c)\), \(\deg B_2\le2-k\), hence \(bw\)
has the same expression modulo \(U\) (subtract \(bu\)).
In particular within a label its \(bw\)-pool is
\(q_{\rm pool} B_2\).

At \(\tau\), the actual \(R\) is \(P(\tau)\mathbf1-v\)
on the block (any separate \(h\) subtraction is elsewhere
or chosen zero there). Its literal support in the whole
tableau is among \(0,a,\tau,1\).
Testing with their scalar cardinals gives
\(b_{\tau} R=\beta_\tau P(\tau)\) and \(q_\tau R=0\).
Here \(q_\tau\) denotes the local covector, not the scalar
pool. It follows that
\[
  (q w)_{\mathrm{pool},\tau}=P(\tau) q_{\mathrm{pool},\tau},
  \qquad
  b_{\mathrm{pool},\tau}=\beta_\tau+
           q_{\mathrm{pool},\tau}B_2(\tau)/P(\tau).
\]
The local restriction \(F_\tau\) by multiplying the
true \(F\) by the physical \(\tau\) indicator lies in
\(D_\infty\), since \(F\in E_7\) and \(D_\infty\) is
\(C\)-invariant. It is supported strictly later than
\(i_a\): all earlier \(F\) entries are zero and its
clock differs from \(a\). The same holds for \(K_\tau\)
using \(K\in E_8\). No assumption is made about the
number or shape of physical states at this extra clock.

Write the two forward polynomials
\(N=T+P U_3,\ M=H+P U_4\) coming from the true
\(F=T(c)+u+w U_3(c)\) and
\(K=H(c)+u'+wU_4(c)\).
Pair the earliest reverse row with the actual \(F_\tau\)
and \(K_\tau\); the \(U\) residual vanishes on these
localized actual vectors. The first true pairing uses
\[
  b F_\tau=\beta_\tau T(\tau)
       +q_{\mathrm{pool},\tau} B_2(\tau)N(\tau)/P(\tau),
  \qquad q F_\tau=q_{\mathrm{pool},\tau} N(\tau).
\]
The second replaces \(T,N\) by \(H,M\).
In particular the first gives
\[
 q_{\mathrm{pool},\tau}N(\tau)
      [B_2(\tau)S_1(\tau)+P(\tau)R_5(\tau)]
        =-\beta_\tau P(\tau)T(\tau)S_1(\tau).
 \tag{1}
\]
The right side is nonzero (all contacts are fixed and
checked). Thus \(q_{\mathrm{pool},\tau}\ne0\),
\(N(\tau)\ne0\), and subtracting the second pairing
after multiplication gives \(M(\tau)T(\tau)=N(\tau)H(\tau)\).
This argument does not posit a clean \(\tau\) row, a
single hidden amplitude, or any individual sign for its
physical weights.

## 3. Barycentric count and the fixed quartic product

The local trace quotient of \(D_\infty\) at \(\tau\)
by \(U_f\) has dimension at most two (\(1,w\)).
It is exactly two because the local \(b,q\) tests
are independent modulo \(U_f\): both annihilate it,
\(bR\ne0,\ qR=0\), and \(q_{\rm pool,\tau}\ne0\).
Thus \(\tau\) contributes one actual head label and two
trace dimensions outside \(U_f\).
At all other clocks the mask-free trace has one
dimension for each actual clean and fixed-amplitude
head state present. Count the \(z=2\) mask/core
dimensions, the three forced clean 0,\(a\),1 classes,
the \(m-1\) off-\(\tau\) head labels, the \(t\) present
clean \(P\)-root classes, and the two unmasked
trace dimensions at \(\tau\). Hence \(m+t=13-k\).
The \(q\)-annihilated head band has degree cap \(7-k\).
The terminal reduction by \((x-1)G\) with
\(\deg S\le3\) makes all scalar \(q\) moments
through \(11-k\) zero. The exact supported labels
are therefore all \(m+t\) head and present clean
labels; their pooled row is
\(q_{\rm pool}=\kappa/(P_T H_*)'\).
Here \(H_*\) is the full head hull and \(P_T\) the
present clean \(P\)-root hull. This follows from
Vandermonde, no positivity of any \(q\) used.

At a present clean \(P\)-root, \(bv=0\) on its
class and \(q\) pool is nonzero. Hence the true
weighted head \(B_2\) vanishes at \(P_T\).
Write \(P_U=P/P_T,\ B_1=B_2/P_T\).
The ordinary deviation from Lobatto is exactly
\(\delta=\kappa B_1/(P H_*)'\) on its support.
At a head outside \(\tau\), use \(v=w=P(c)\) and
\(bv=qB_2\) on the actual head class, with all
forced clean/mask contributions already known.
At \(\tau\) the local ordinary pool formula above
gives the same head relation
\(\delta_\tau=q_{\mathrm{pool},\tau}B_2(\tau)/P(\tau)\).
The candidate signed deviation has zero scalar
moments through thirteen because \(\deg B_1\le
2-k-t=m-11\), and it agrees on all head labels.
Its difference from the real deviation is supported
on the at most four \(P\)-roots and so is zero.
This proof does not require an actual \(\tau\)-class
with ordinary weight \(\beta_\tau\) by itself.

Let \(\Omega\) be the earlier off-\(\tau\) head hull,
\(\Lambda\) the later off-\(\tau\) head hull, using
earliest physical occurrence of each such state.
Set \(j=\deg\Omega\), \(H_*=(x-\tau)\Omega\Lambda\).
Causality gives \(N=\Omega A_*, M=\Omega C_*\),
\(\deg A_*\le7-j,\ \deg C_*\le8-j\), because
\(w=P\) at every off-\(\tau\) head and the true
earlier forward vectors vanish there.
At a late off-\(\tau\) head class, the pooled
earliest reverse equation gives
\[
 R_*=B_1 S_1+P_U R_5=\Lambda B_*,\quad
 \deg R_*\le m-4,\quad\deg B_*\le j-3 .
\]
Indeed its head ratio \(b/q=B_2/P\), and
\(\deg(P_U R_5)\le(4-t)+(5-k)=m-4\);
the \(B_1 S_1\) bound is the same.
At a missing \(P\)-root, \(\delta=-\beta\);
at a present \(P\)-root, its entire clean class
is later than \(i_a\), allowing the same signed
subtraction of the true earlier compensated
reverse row as in the core-free two-core proof.
Thus at every \(P\)-root \(r\)
\[
 R_*(r)=-\beta_r P'(r)H_*(r)S_1(r)/\kappa .
\]
Consequently \(\kappa A_* B_*(r)=-\beta_r
Q'(r)T(r)S_1(r)\), since \(N(r)=T(r)\) and
\(H_*=(x-\tau)\Omega\Lambda\).
At \(\tau\), divide (1) by \(P_T(\tau)\).
Using \(q_{\mathrm{pool},\tau}
=\kappa/[P_T(\tau)\Omega(\tau)\Lambda(\tau)]\)
and \(Q'(\tau)=P(\tau)\) gives the same product
contact. The ratio \(C_* H\) comparison is
precisely \(C_*(r)T(r)=A_*(r)H(r)\) on all five
fixed \(Q\)-roots (literal \(N=T,M=H\) on \(P\)-roots,
and the two true pairings gave it at \(\tau\)).
Thus the polynomial product is the same fixed
quartic \(F_a=\kappa A_* B_*\) because its degree
is at most four.

## 4. Same fixed exits, no stage merging shortcut

The [minimum-four prefix](../dirk14-m4-rank-three-corefree-minimal-prefix/README.md)
and its
[pencil exclusion](../dirk14-m4-rank-three-corefree-four-head-pencil-exclusion/README.md)
give \(j\ge5\) here unchanged. Both use only the
actual clean \(a\) nonzero diagonal, the first-three
cubic-line law, and the literal grade-five anchored
prefix correction by \(C-\tau\), which kills the
**whole** \(\tau\) block. Off \(\tau\), an earlier
unmasked head has a single genuine value \(v=w=P(c)\),
so its copies all match in these tests. The first three
retained proper labels in the minimum-four dispatch
are still among those earlier off-\(\tau\) head labels
and possibly \(\tau\); no assumptions on the latter
amplitudes entered the arithmetic.

If \(j\ge6\), then \(A_*,C_*\) have caps \(1,2\),
forbidden by the
[exact five-point determinant](../dirk14-m4-rank-three-corefree-exactly-five-heads/README.md).
If \(j=5\), caps \(2,2,3\) for \(A_*,B_*,C_*\)
give precisely the
[six-site quadratic-factor census](../dirk14-m4-rank-three-corefree-two-core-exclusion/README.md),
also forbidden. This excludes the specified two-core
terminal identity and hence the high-support branch.

    bash replay.sh
    lean -j1 TwoCorePooled.lean
    sha256sum -c SHA256SUMS

All earlier fixed scalar batches are replayed with no new
unknown coefficients. Stock Lean verifies the two linear
algebra identities for the local signed pairings. The
rank, chronology and repeated-state arguments are
mathematical and not asserted as a native RK proof.
