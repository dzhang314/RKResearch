# Real width-20 DIRK14: the marked, extra-seventh-direction, zero-pool mesh

**Scope.** Consider the real lower triangular width-20 order-14 case with \(b_s\ne0,\ c_s=1,\ e_6=13,\ e_7=15,\ e_{11}=19\), and the genuine \(f_7=8,\ \delta=1\). The preceding [terminal normalization and flag](../dirk14-width-twenty-terminal-one-cubic-normalization/README.md#3-a-genuine-quadratic-adjoint-generator-when-e_715-but-e_11-is-nonfull) supplies the true terminal-zero quadratic generator \(q\in M_2\), the actual sixth and seventh terminal bands, and full \(E_{12}\). Assume every numerical pool of \(q\) is zero. We prove an exact seven-label pair and mask census for this case; we do not exclude it.

Grade means rooted-tree order minus one, \(C=\operatorname{diag}(\mathbf c)\) and \(Y=I-C\). Use the true \(M_j=\operatorname{Ann}E_{13-j}\) and their terminal-zero spaces \(M_j^0\); here \(M_j^0=q\mathcal P_{j-2}(Y)\) for \(2\le j\le7\). The marked terminal coordinate belongs to \(E_7\) but not \(E_6\). The actual \(F_6\) is terminal-zero of rank six; the terminal-zero part \(F_7^0=F_6+CF_6\) has rank seven, and \(F_7=F_7^0\oplus\mathbb R L_7(c)\). Here \(L_7(1)=1\) is the shifted Legendre normalization. All these statements concern actual stage vectors. A bar in this proof means **linear restriction** to the first nineteen physical rows, not a smaller tableau or a preservation of order under that restriction.

## 1. The seven contributing nonterminal labels have an exact kernel mesh

Since \(\bar E_6=\operatorname{Ann}(q\mathcal P_5(Y))\) in nineteen coordinates, all whole-clock indicator vectors belong to \(\bar E_6\) by the zero numerical \(q\) pools. For each numerical clock \(\xi\), the full indicator \(I_\xi\) is therefore in \(E_6+\mathbb R\mathbf e_s\); write \(I_\xi=H_\xi(c)+f_\xi+\lambda_\xi\mathbf e_s\), \(H_\xi\in\mathcal P_6,\ f_\xi\in F_6\). Let \(\mu_\xi\) be the ordinary signed \(b\)-pool at that clock. Pair with \(\mathbf b\odot L_7(c)\) and with \(\mathbf b\odot (1-c)Q(c)\), \(Q\in\mathcal P_6\). These are true ordinary grade-thirteen tests. They give
\[
    \lambda_\xi b_s=\mu_\xi L_7(\xi),\qquad
    \int_0^1 (1-x)H_\xi(x)Q(x)\,dx=(1-\xi)\mu_\xi Q(\xi).
\]
At \(\xi=1\), the positive weighted Gram forces \(H_1=0\); then the terminal coordinate gives \(\lambda_1=1\) and \(\mu_1=b_s\).

For \(\xi\ne1\), the right reproducing kernel \(K_6^{(1-x)}\) gives \(H_\xi=(1-\xi)\mu_\xi K_6^{(1-x)}(\xi,\cdot)\). Its terminal value is \(-\lambda_\xi\). Hence every nonterminal numerical clock with nonzero pooled \(b\) is a root of
\[
 S(x)\coloneqq (1-x)K_6^{(1-x)}(x,1)+L_7(x)/b_s
  = K_6^{(1)}(x,1)+(1/b_s-49)L_7(x).
\]
The second equality holds because both kernel terms reproduce evaluation at one under the corresponding laws, and the difference from the ordinary degree-six kernel is orthogonal to \(\mathcal P_6\). Its coefficient of \(L_7\) follows from \(K_6^{(1)}(1,1)=\sum_{j=0}^6(2j+1)=49\). Weighted scalar quadrature requires at least seven nonterminal labels with nonzero \(b\)-pool: the square of the hull of at most six such clocks would contradict the exact positive \((1-x)\)-integral. Thus the seven roots of \(S\) are distinct and are exactly those seven labels; \(b_s\ne1/49\) since otherwise \(S\) has degree six. There is no assumption that these seven clocks are all in the interior.

At \(e_s\in E_7=\mathcal P_6(c)\oplus F_7\), the scalar polynomial is \(b_s K_6^{(1)}(1,x)\) by the genuine degree-six pairing. Decompose its pure part into \(F_7^0\) plus \(\alpha L_7(c)\). Literal terminal evaluation gives \(\alpha=1-49 b_s\ne0\), since \(F_7^0\) vanishes there. Consequently
\[
                         \bar E_7=\mathcal P_6(\bar c)\oplus\bar F_7^0 ,
\]
the directness following from its rank fourteen. In particular the extra \(L_7\) direction has been eliminated by the physical terminal mark, not discarded without a relation.

## 2. All nine- and eight-label possibilities are impossible

Let \(U\) be the maximal clock-invariant subspace of original \(F_6\), \(r=6-\dim U\ge1\). The real one-exit compression with \(F_7^0=F_6+CF_6\) gives \(F_6=U\oplus w\mathcal P_{r-1}(c)\) and \(F_7^0=U\oplus w\mathcal P_r(c)\), with all \(w,U\) entries zero at the terminal. This is the same [symmetric clock compression proof](../dirk14-width-twenty-tight-quadratic-nonzero-pools/README.md#1-a-zero-pool-at-every-clock-forces-at-least-sixteen-defect-active-physical-rows), independent of the physical size. Since all whole-clock constants are already in \(\bar E_6\), the true ordinary band starts \(\bar E_7=\bar E_6+C\bar E_6\). Every subsequent retained rank gain through degree twelve is one, and the actual annihilators at degrees \(7,\ldots,11\) are the noninvariant \(q\)-polynomial bands. Therefore
\[
                \bar E_j=\mathcal P_6(\bar c)\oplus\bar U
                              \oplus\bar w\mathcal P_{r+j-7}(\bar c),
                        \qquad 6\le j\le12.
\]
At every \(q\)-active numerical clock \(\xi\), \(\sigma_\xi\coloneqq\sum_{c_i=\xi}q_i w_i\) is nonzero: otherwise the restriction of \(q\) to that block would kill the constant, local \(U\), and \(w\), hence kill that block of full \(\bar E_{12}\). These \(\sigma_\xi\) have zero moments through degree \(r+4\) by the genuine \(E_{11}\) annihilation. There are at least \(r+6\ge7\) distinct \(q\)-active labels, and there are at most nine since every such zero-pooled label needs at least two retained physical rows.

For \(k=3,5\) and \(f\in F_k\), genuine products against the ordinary inputs give
\[
                     q\odot f=qP(Y),\qquad \mathbf b\odot f=qQ(Y),
                           \quad \deg P\le k,\quad\deg Q\le k-2 .
\]
In the first identity the terminating covector is zero at the terminal, so it uses the true \(M_{k+2}^0\), including \(M_7^0\) at grade five. In the second it is the ordinary \(M_k\). On every clock whose total \(b\)-mass on \(q\)-active physical rows is nonzero, \(P\) vanishes, because \(\mathbf b\odot f\) pools to zero. At a \(q\)-clean row with \(b_i\ne0\), \(f_i\) already vanishes directly. Thus if at least \(k+1\) numerical labels keep a nonzero \(b\)-mass among their dirty rows, \(F_k\) is supported solely on the literal joint-zero axes \(b_i=q_i=0\). All coordinates of \(F_k\subset F_6\) are already terminal-zero.

With nine dirty labels, there is at most one retained row outside their \(q\)-support. At least six of the seven contributing nonterminal labels still have nonzero \(b\)-mass on the \(q\)-support. Hence \(F_5\) would be contained in at most one joint-zero axis, impossible. With eight dirty labels, at most three retained rows remain outside the \(q\)-support; thus at least four contributing labels keep \(b\)-mass there. The same result for \(F_3\) puts at least two real joint-zero axes among those three, since \(\delta=1\) forbids \(C(2)\) and \(f_3\ge2\). There is then at most one \(b\)-live, \(q\)-clean retained row. The previous six-label test applies to \(F_5\) again and contradicts its required dimension at least four. This excludes both counts. There are exactly seven dirty labels, \(r=1,\ \dim U=5\), and \(F_6=U\oplus\mathbb Rw\).

## 3. Exact pair and mask placements in the only remaining branch

Since \(CF_5\subset F_6\) and \(Cw\) exits \(F_6\), \(F_5\subset U\). If \(f_5=5\), this makes \(F_5=U\) invariant; the genuine outgoing two-detector cut at grade five would force \(f_6\ge7\), impossible. Thus \(f_5=4,\ f_4=3\).

Let \(K\) now denote the literal coordinate subspace on all retained joint-zero axes. Each such axis is genuinely in \(F_6\): its restriction lies in \(\bar E_6\), and its scalar component is forced zero by the original \((1-x)\mathcal P_6\) Gram. The terminal coordinate is zero both in \(F_6\) and on that axis. Thus \(K\subset U\). For any local \(u\in U\), \(\mathbf b\odot u\in M_6=q\mathcal P_4(Y)\); the six other dirty labels kill its multiplier, so \(\mathbf b\odot U=0\) pointwise.

If \(F_5\) is invariant, localize any \(f\in F_5\) at a dirty label. It is constant on the \(q\)-active coordinates of its clock by the preceding grade-five identity. The paid \(q^{\mathsf T}(w\odot f)=0\) through grade eleven and \(\sigma_\xi\ne0\) force that value to vanish. Hence \(F_5\subset K\). If \(\dim K=4\), it is the full four-axis \(F_5\) and the [two-debut rank contradiction](../dirk14-width-twenty-tight-quadratic-nonzero-pools/README.md#3-the-true-fourth-to-fifth-advance-contradicts-the-coordinate-mask) applies. If \(\dim K=5\), all five retained non-dirty slots are joint ghosts and \(U=K\); this is the \(m=0\) outcome below.

Otherwise \(U=F_5+CF_5\) by dimensions and the actual exit. Every \(U\) vector is constant on the \(q\)-active rows of a single numerical label, by the degree-five pointwise identity for \(F_5\). Localize by \(C\) and subtract all its actual \(K\)-coordinates. Since \(\mathbf b\odot U=0\), the remaining part is zero or a multiple of an indicator of the entire \(q\)-active block of a clock where all those physical weights \(b_i\) vanish. Conversely each such indicator belongs to \(U\): it kills \(q\mathcal P_5(Y)\) by the zero pool, lies in retained \(E_6\), and has zero scalar part by the same weighted Gram. Therefore \(U\) is the span of the \(h\) literal joint-ghost axes and \(m\) such disjoint dirty-block indicators, with \(h+m=5\).

At most \(7-m\) of the seven contributing nonterminal labels can have a \(b\)-live dirty row. Thus the other at least \(m\) labels need distinct actual nonterminal \(b\)-live, \(q\)-clean rows. Counting in nineteen retained slots gives at least \(14+h+m=19\); equality holds throughout. Consequently all seven dirty blocks are exactly doubles (opposite nonzero \(q\) entries), there are exactly \(h\) joint-zero axes and \(m\) distinct \(b\)-live, \(q\)-clean physical rows. The \(7-m\) contributing labels having dirty weight are the unmasked dirty labels. The other \(m\) contributing labels have their ordinary weight on the clean rows. A clean label is not asserted to differ numerically from a *masked* dirty label, and no triangular folding is performed. The \(m=0,\ U=K\) invariant alternative above has exactly the same count.

If \(m\ge1\), define the nonzero functional \(\Lambda:U\to\mathbb R\) by \(\Lambda(u)=q^{\mathsf T}(w\odot u)\). Its coefficients on all \(m\) dirty-block masks are nonzero (the \(\sigma_\xi\)), and its coefficients on the joint-zero axes vanish. The grade-eleven pairing gives \(F_5=\ker\Lambda\). If \(m=1\), \(F_5\) is the entire coordinate subspace of four joint-zero axes, which is impossible as before. If \(m=2\), both \(\Lambda\) and \(\Lambda C\) kill \(F_4\) and are independent since the two mask clocks are distinct. Thus \(F_4\) is exactly the three-dimensional coordinate ghost space, invariant, which contradicts the actual single outgoing gain \(f_5-f_4=1\). Hence the remaining mask counts are exactly the necessary alternatives **\(m=0,3,4,5\)**. No such configuration is asserted to exist, and nonzero numerical \(q\)-pool branches are not included.

## Replay

Both exact modes verify the degree-six kernel at one and independently enumerate the physical row/pool/ghost accounting. The genuine graded and original tableau implications are the mathematical argument above, not a new Lean-native exclusion.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
