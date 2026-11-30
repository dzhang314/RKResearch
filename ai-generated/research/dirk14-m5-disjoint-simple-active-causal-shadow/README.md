# Real DIRK14 disjoint simple active proper pole: calibrated causal shadow

**Scope.** Use the real width-19 order-14 ordinary DIRK \(C(2)\),
literal-terminal-one full-\(E_{11}\) \(M_5\) chart, \(k=2,\ z_{\rm core}=1\),
\(f_5=3\), nonzero numerical \(q\)-pools, true nonzero local cubic
\(h=\mu H\), and \(Hw=0\). The genuine affine fourth factor is
\(v=wL(c),\ L=x-\theta\), with a simple active proper pole
\(P=LQ,\ Q(\theta)\ne0,\ D(\theta)=0\), and
nonzero terminal remainder \(\Delta=TK\).
Together with the two listed physical openings this
excludes **all proper simple active nonidentity poles** at either
\(M_4\) flag, including when no literal clean exists at the pole.
No closure of an off-grid pole follows from this result.

## 1. Literal split and grade-six calibration to the first amplitude

The [causal conjugation](../dirk14-m5-disjoint-simple-active-causal-conjugation/README.md)
and its local geometry apply to the two first distinct physical
unmasked amplitudes \(w_e,w_\ell\) at \(\theta\), with forward pivot
indices \(i_e<i_\ell\). Positive ordinary pooled mass and zero
ordinary \(w\)-moment make the local trace two-dimensional, even
without any amplitude-zero row. If \(w_e=0\), the first unmasked
pole row is an actual clean, and both true grade-four prefix
conditions of the [missing-ratio result](../dirk14-m5-disjoint-simple-active-one-missing-ratio/README.md)
apply; that case is excluded. If both pivots precede the first
true nonpole proper clean, the
[early two-pivot proof](../dirk14-m5-disjoint-simple-active-virtual-first/README.md)
excludes that case. In the remaining argument \(w_e\ne0\), and
the first literal nonpole proper clean \(a\) strictly precedes \(i_\ell\).
There is a literal clean at each of the five other proper labels,
the origin and the terminal by the local single-head trace.

At this fixed proper pole the actual simple remainder and terminal
give
\[
 S(\theta)=0,\quad K=L K_0,\quad T=tL\ (t\ne0),\quad
 G+(S/L)Q=tK_0,\qquad \gcd(Q,G)=1.
\]
In particular \(P(0),P(a)\ne0\), and all off-pole actual head
amplitudes are \(w=Q/L\). Choose affine \(B\) by the true first
pole amplitude:
\[
 B(\theta)=K_0(\theta)/Q(\theta),\qquad
 Q(\theta)B'(\theta)=K_0'(\theta)-Q'(\theta)B(\theta)+w_e B(\theta).
\]
The polynomial \(U=(K_0-QB)/L\) is well-defined, degree six,
with \(U(\theta)=-w_eB(\theta)\). Hence the actual grade-six vector
\(Z=U(c)+wB(c)-U(\tau)H\) vanishes on every off-pole head and on the
mask, and at a raw unmasked pole its value is
\(B(\theta)(w-w_e)\). This is an actual identity on **all** such
physical entries, not a claim that \(Z\) is globally clean there.
In particular that value is zero at all unmasked pole entries
before the second distinct pivot \(i_\ell\).

Use the true grade-five clean-only profile
\(\Theta=P(c)-L(c)v-P(\tau)H\). Choose \(\alpha,\zeta\) to make
\(\Phi=Z-(\alpha+\zeta C)\Theta\) have scalar model \(F\) satisfying
\(F(0)=F(a)=0\), possible since \(P(0),P(a)\ne0\).
It is true \(E_6\), with \(F=x(x-a)Q_*,\ \deg Q_*\le4\).
Its actual support at the pole is the **same** as that of \(Z\)
because \(\Theta=0\) on the entire pole block. Off pole it is
literal clean-only. It is zero throughout the physical prefix
through the first \(a\)-clean. At \(\theta\),
\(F(\theta)=-w_eB(\theta)\ne0\).

From the polynomial \(K=L^2U+P B\) and the terminal remainder,
\(G=T U+P V_2\) with \(\deg V_2\le2\):
\(L(G-TU)=Q(TB-S)\), so \(Q\mid G-TU\) and \(L\) divides that
quotient by \(G(\theta)=T(\theta)=0\). The degree bound follows
from \(L^2V_2=TB-S\). The numerator \(V_2+T(\alpha+\zeta x)\)
vanishes at both \(0,a\), so for some scalar \(\gamma\)
\[
                          G=T F+\gamma x(x-a)P.                \tag{1}
\]
If \(\gamma=0\), \(F=G/(tL)\) has true \(J F(a)\ne0\) by the
fixed unequal-center Jacobi test in the
[clean-shadow proof](../dirk14-m5-disjoint-invariant-quintic-clean-reduction/README.md).
But \(A\Phi\) vanishes there by actual causality, so its pure
grade-seven error vanishes at this literal clean, a contradiction.
Thus \(\gamma\ne0\).

## 2. Reverse chronology and the exact calibrated signed residue

Use the actual causal two-pivot \(\pi,E\), then its lower triangular
same-clock conjugation since \(w_e\ne0\). The sole ordinary pole
coordinate is at \(i_\ell\) with mass \(\beta_\theta>0\), and the
independent head coordinate at \(i_e\) has zero ordinary mass and
signed value \((qw)_{\rm pool}(\theta)=\eta/K_0(\theta)\ne0\).
To compute the signed ordinary coordinate, the true unnormalized
trace values satisfy
\[
\begin{split}
 (w_\ell-w_e)\beta_\ell&=-w_e\beta_\theta,\\
 (w_\ell-w_e)W_\ell&=(qw)_{\rm pool}(\theta)-w_e q_{\rm pool}(\theta).
\end{split}
\]
The normalizing multiplier \(\beta_\theta/\beta_\ell\) therefore gives
\[
 W^{\rm ord}_\theta=q_{\rm pool}(\theta)
                            -(qw)_{\rm pool}(\theta)/w_e
   =-\eta t/[Q(\theta)G'(\theta)]-\eta/[w_eK_0(\theta)] .
\]
This uses the *whole* true raw q and qw pools through the two
actual moments; it does not ignore later distinct amplitudes.
Differentiating (1) at \(\theta\) gives
\(G'(\theta)=t F(\theta)+\gamma\theta(\theta-a)Q(\theta)\).
Since \(F(\theta)=-w_eK_0(\theta)/Q(\theta)\), this exact signed
ordinary residue is
\[
                   W^{\rm ord}_\theta=\eta\gamma/[Q_*(\theta)G'(\theta)].
\]
At any other proper \(r\ne a,\theta\),
\(Q_*(r)=-\gamma Q(r)/t\) by (1) and the guarded \(L(r)\ne0\);
the same formula \(W^{\rm ord}_r=\eta\gamma/[Q_*(r)G'(r)]\)
is the actual off-pole signed clean remainder after subtracting
any physical head residue. Thus every proper ordinary contact
other than the earliest \(a\) has the required nonzero actual
signed coefficient; the first four reverse contacts never use \(a\).
The terminal and mask are signed silent; all distinct head
channels are ordinary silent and signed nonzero. The normalized
same-clock change respects the physical reverse chronology and
changes neither \(I-E\pi\) nor its clock invariance.

## 3. Four or five true forward contacts even when the pole is a pivot

Order the six proper labels by their **first usable physical
forward pivots**: use the earliest literal clean rep for each
nonpole label, and use \(i_\ell\) for \(\theta\). These positions
reverse exactly to those of the ordinary coordinates just
constructed. Let \(a,b,c\) be the first, second and third labels
in this ordering. By assumption \(a\ne\theta\), with its literal
first clean. The first four scalar contact equations are
\[
 JF(a)=JF(b)=0,\qquad
 J[(x+a)F](a)+\lambda H_8(a)
    =J[xF](b)+\lambda H_8(b)=0,\quad H_8=L_6+L_7 .             \tag{2}
\]
To prove them, the actual input \(\Phi\) is zero through \(a\)
and strictly before \(b\), including all raw pole rows if
\(i_\ell\) is not yet present. Its true \(F_8\) commutator
\(K_A\Phi=(CA-AC-A^2)\Phi\) is zero on the whole earlier
prefix. Its one scalar leakage has zero at the literal \(a\)
clean, so is zero by \(H_8(a)\ne0\). If \(b\ne\theta\),
the commutator then vanishes at the literal \(b\)-clean.
If \(b=\theta\), the earlier raw \(i_e\) row has zero value
and \(w_e\ne0\), so its now pure local \(w\)-coefficient at
\(\theta\) must vanish. This makes the true commutator zero
also at the physical \(i_\ell\) row. In either case the usual
literal diagonal square refunds that actual row, or its
input is already zero there. In particular both \(A\Phi\)
and \(A(C\Phi)\) vanish there. At \(b=\theta\) they also
both vanish at the actual earlier \(i_e\); their true
\(E_7/E_8\) scalar values at \(\theta\) are consequently
zero by the two distinct physical amplitudes. At a nonpole
clean row this is the direct actual scalar sample.
These are the second-center equations in (2).
At \(a\) the literal zeros give the first-center equations;
the two highest errors share one \(\lambda\) since their
inputs differ by a true grade-six vector.

For the third use \(R=(C-b)\Phi\in E_7\).
Its whole strict physical prefix before \(c\)'s chosen row is
zero. In particular when \(b=\theta\) the multiplier kills
*every* raw pole amplitude. If \(\theta\) is later than \(b\)
and no later than \(c\), all raw pole rows through the strict
prefix still have their first amplitude. Thus \(f=K_A R\in F_9\)
is literally zero on the same prefix, and we can test the
third physical diagonal.

For the grade-nine refund, insert the \(\beta\)-pools at the
usual literal first cleans away from the pole, and insert
the actual two coefficients \(\beta_e,\beta_\ell\) at the
two raw pole pivots. This is \(E\pi b=E'\pi'b\). Define the
normalized pole sample of \(f\) by
\((\beta_e f_e+\beta_\ell f_\ell)/\beta_\theta\);
this is a genuine ordinary scalar read with no sign assumption.
When \(b=\theta\) it is zero because both actual entries are
in the strict prefix. When \(c=\theta\) it is
\(\beta_\ell f_\ell/\beta_\theta\) since the earlier \(f_e\)
is zero; thus it is zero **exactly when** the actual third
commutator is zero, as \(\beta_\ell\ne0\).
At all other labels use the actual usual clean sample.

As before, \(M_4=U_r\) refunds the third: the pure grade-nine
scalar moments through four of these eight samples, anchored
at the origin, leave only the two \(H_8,H_9\) lines after
Lobatto integration; their two earlier proper zeros force the
third. In the unmatched flag the actual \(d\) is local and
kills \(f\); the effective one remaining discarded correction
has a fixed label \(\sigma\ne1\), since every off-pole
nonclean raw ordinary weight is in \(\mathbb Rd\) by \(bv,bH\).
If \(\sigma\notin\{0,a,b,c\}\), correcting only that sample
does not affect these zeros and still refunds the third.
If not refunded, the actual reflected erasure is
\(u=1-\sigma\in\{1,y_4,y_5,y_6\}\).
A refunded third has \(AR\) zero at the actual pivot by its
literal diagonal square (or already zero input).
If \(c=\theta\) its earlier \(AR\) value at \(i_e\) is also zero;
two actual amplitudes again give the pure scalar value.
This provides precisely the fifth contact
\[
              J[(x-b)F](c)+\lambda H_8(c)=0.
\]
The same \(\lambda\) is justified by the true E6 difference
of \(R\) and \(C\Phi\). There is no claim that the raw
commutator is class-constant in unmatched \(M_4\).

The exact fixed/binary reverse grammar in the
[constant-remainder arithmetic](../dirk14-m5-disjoint-invariant-quintic-constant-remainder/README.md)
now applies: these are its four/five true contacts on \(Q_*\);
the genuine normalized proper ratios are those of \(Q_*\);
the six proper labels have the certified opposite chronology;
and the discarded input correction is unchanged in the
causal conjugation. All real candidate branches are rejected
by the fixed finite replay, even when the second or third
forward coefficient was at a nonzero-amplitude raw pole row.
This completes the remaining proper-pole chronology.

~~~sh
bash replay.sh
lean -j1 CausalShadow.lean
sha256sum -c SHA256SUMS
~~~

The portable scalar module proves the cleared two-pivot signed
residue and the first-amplitude cancellation. The actual rank,
moment, and physical chronology remain the mathematical proof;
its fixed arithmetic is byte-pinned below.
