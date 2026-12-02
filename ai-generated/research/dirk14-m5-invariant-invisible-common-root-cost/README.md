# Real DIRK14 width 19: every common terminal root consumes an extra literal state

Use the [real saturated invariant invisible \(M_5\) one-repeat chart](../dirk14-m5-invariant-invisible-class-geometry/README.md) with \(k=1,z=2,F_4=U_f,f_5=4,0\ne d\in U_r\), nonzero numeric pooled \(q\). Keep \(e_s=G(c)+u_s+w S(c)\), \(G=xD\), \(J=\gcd(G,S)\) monic of degree \(j\le3\), \(G_0=G/J,\ S_0=S/J\), the actual signed affine multiplier \(bw\in U_r+qB\), and the monic hull \(H_m\) of \(m\) distinct head labels. A head class is a literal class with \(w\ne0\); a clean class has \(w=0\) and both mask coordinates zero. There are eighteen literal classes and one excess physical copy; the argument counts classes, not ordinary live weights. In particular it does not merge any physical copy of the actual tableau.

This packet excludes **nonzero \(B\) with a mask overlap and \(S(0)\ne0\)**, and **nonzero \(B\), disjoint masks, \(S(0)\ne0\) with the fifth proper repeat clean**. It fixes the possible head counts and reverse transforms in the other nonzero-\(B\) charts. It does not treat \(B=0\) beyond the earlier packets or improve the unrestricted bound.

## 1. A common root cannot use just one head and no clean class

Write \(\mathcal Q,\mathcal W,\Delta=\mathcal B-\mathcal B_0\) for the actual signed Cauchy transforms of \(q,qw\), and the difference of ordinary numerical pools from the fixed positive Lobatto rule. The exact canceled equations from the previous packet are
\[
 G_0\mathcal Q=-S_0\mathcal W,\qquad
 G_0\Delta=-S_0 B\mathcal Q,\qquad
 \mathcal W=U/H_m,\ \deg U\le m-8 .
\]
At every common root \(r\) of \(G,S\), \(G_0(r)\ne0\) because \(G\) has simple roots. Such a root is one of the fixed nonterminal Lobatto labels, with \(\beta_r>0\). It is not the actual terminal \(x=1\). Any mask at that clock has zero ordinary class pools; an unoverlapped mask additionally has zero \(q\) pool, since it is one literal amplitude class and \(q\) kills its indicator.

Suppose no clean class exists at \(r\), and there is at most one head class. Then there is no mask overlap at that clock, as overlap requires two nonzero head values. If there is no head class, the three actual \(b,q,qw\) pools all vanish, so the second equation gives \(G_0(r)(-\beta_r)=0\), impossible. If the unique actual head has value \(w_r\ne0\) and class \(q\)-sum \(W\), the three physical pools are
\[
 q_{\rm pool}=W,\qquad (qw)_{\rm pool}=Ww_r,\qquad
 b_{\rm pool}=B(r)W/w_r
\]
by the actual class identity \(\bar b w=W B\). Taking simple residues gives
\[
 G_0(r)W=-S_0(r)w_r W,\qquad
 G_0(r)(b_{\rm pool}-\beta_r)=-S_0(r)B(r)W .
\]
Multiply the second equation by \(w_r\) and compare using the first and \(b_{\rm pool}w_r=B(r)W\). One obtains \(G_0(r)w_r\beta_r=0\), a contradiction. No division by \(W\) or \(B(r)\) is made. Therefore at each of the \(j\) common roots there is an actual clean class or at least two head classes, costing at least one additional class beyond counting one per head label.

If \(B(r)=0\) at a common root, the second canceled equation has zero ordinary difference residue there (all poles of actual transforms are at most simple). Therefore the actual ordinary pool equals \(\beta_r\). Each head class there has ordinary pool zero by the class relation, and every mask class has zero ordinary pool. Hence a clean class **must** be present, with ordinary class pool exactly \(\beta_r\), even if two active mask/head classes are already present.

## 2. Consequences for nonzero \(B\) with no mask overlap

The two mask classes, and the literal terminal, are additional to the \(m+j\) count. If \(0\notin J^{-1}(0)\), the actual origin is another additional class. These counts give
\[
     m\le 15-j-\mathbf 1_{\,0\notin J^{-1}(0)} .
\]
For \(B\ne0\), the earlier sharp residue bound always gives \(m\ge14-j\); if \(B\) has no zero at a \(G_0\)-root it gives \(m\ge15-j\). Specifically any nonzero \(U(r)\) at \(G_0(r)=0\) produces a nonzero \(q\) pool on an actual clean class there and forces \(B(r)=0\); \(U\) has at most degree \(m-8\). Note \(0\in J^{-1}(0)\) is equivalent to \(S(0)=0\).

If \(0\notin J^{-1}(0)\), we therefore have **\(m=14-j\)**, and every noncommon clean class beyond the already counted actual origin would exceed width. The polynomial \(U\) must vanish at all but exactly one of the \(7-j\) \(G_0\)-roots and has degree exactly \(6-j\); otherwise it would require too many roots. The only possible root of \(G_0\) with nonzero \(U\) is the origin (the nonzero pool requires an actual clean class). Consequently the exact signed structure is
\[
             B(x)\propto x,\qquad U(x)\propto G_0(x)/x,\qquad
                         \mathcal Q(x)\propto S_0(x)/(x H_m(x)).
\]
Proportionality here and below means a nonzero constant factor; it is not a positivity assertion. All the other fixed \(G_0\)-roots are absent as clean classes. The no-overlap prefix cannot use active zero. Its fifth proper repeat, if clean, would have a zero original earliest diagonal, but \(B(t)\ne0\) at that proper clock \(t\) forces its \(W_t=0\), contrary to the earlier true clean-pivot lemma. Thus its fifth repeat must use two distinct nonzero head amplitudes, with an actual common root of \(G,S\) at that clock. This holds for every allowed \(j\), not just \(j=1\).

If \(0\in J^{-1}(0)\), only the following two counts are possible.

* **\(m=14-j\).** The same numerator-degree argument forces exactly one \(G_0\)-root \(r_*\) with nonzero \(U(r_*)\), hence an actual proper clean class there and \(B(r_*)=0\). There is exactly one state of slack in the class count, spent on this extra clean class. No other noncommon clean class is possible. The exact structure is \(B(x)\propto x-r_*,\ U(x)\propto G_0(x)/(x-r_*),\ \mathcal Q(x)\propto S_0(x)/[(x-r_*)H_m(x)]\). A proper clean fifth repeat at a common root is still forbidden by the same \(B(t)\ne0\) and clean pivot.
* **\(m=15-j\).** There is no additional class beyond the \(j\) common-root states, two masks and terminal. No clean class lies on \(G_0=0\). Thus \(U\propto G_0,\ \mathcal Q\propto S_0/H_m\), and \(B\) can be constant or affine from this count alone. If the fifth proper repeat is clean, its zero diagonal forces \(W_t\ne0\), and hence \(B(t)=0\) at this common root. Other forward possibilities remain open.

## 3. The overlap when \(B\ne0\)

At the overlapping mask clock \(\tau\), the two nonzero \(W\) amplitude classes force \(B(\tau)=0\) and give one extra head class beyond the head-label count. If \(\tau\) is outside the common hull \(J\), that extra class is **additional** to all \(j\) common-root costs. If \(\tau\) lies in the common hull, those two head classes account for the generic cost at \(\tau\), but the just-proved positive ordinary residue with \(B(\tau)=0\) forces a further clean class there. Thus in either case the overlap forces at least one extra class **beyond** the total \(m+j\). The other, unoverlapped mask and the literal terminal give two more classes, and the original origin gives another if it lies outside the common hull. It follows that
\[
       m\le 15-j-\mathbf 1_{\,0\notin J^{-1}(0)} .
\]
Because \(B\ne0\) is affine with root \(\tau\), and \(S(\tau)=0\), it has no root at a \(G_0\)-root, so the lower bound is \(m\ge15-j\). Consequently **\(S(0)=0\)** is necessary for any nonzero-\(B\) overlap. We have exactly \(m=15-j\), no class slack, \(B(x)\propto x-\tau,\ U\propto G_0,\ \mathcal Q\propto S_0/H_m\). At \(\tau\) the nonterminal classes are precisely the two overlap amplitude classes if \(\tau\notin J^{-1}(0)\), or exactly these plus the necessary clean class if \(\tau\in J^{-1}(0)\), with no extra unmasked head there. If \(\tau=1\), the literal terminal is distinct, as throughout, and is already counted as terminal.

Thus full real invariance with a nonzero ordinary multiplier has only the saturated state-count configurations above. An active-zero forward prefix or an unequal head repeat may still be possible. No terminal-fit degree-five claim from the escaping chart is used.

## Replay

Run `lean -j1 CommonRootCost.lean` and `sha256sum -c SHA256SUMS`. There is no unknown algebraic census: the ordinary positivity is only the proved fixed Lobatto \(\beta_r>0\), and the residue cancellation is checked module-style on the supported stock Lean releases. The earlier geometry packet verifies the separate fixed diagonal guards used for the proper-repeat exit.
