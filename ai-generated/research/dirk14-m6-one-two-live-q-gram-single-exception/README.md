# Original real DIRK14 M6 (1,2): a one-dimensional orthogonal defect with nonzero numerical q

**Scope.** An original real ordinary lower-triangular order-14 RK
tableau with 19 stages, full \(E_{11}\), actual double gain
\(E_7\to E_8\) and actual clock-invariant reverse/forward dimensions
\((k,z)=(1,2)\) is assumed. At least one numerical pool of the actual
reverse head \(q\) is nonzero. We prove an unguarded support/Gram
reduction at these original ranks, including both \(f_5\) values,
arbitrary raw repeats, nonlocal actual cubic \(d\), and both ordinary
head-pool cases. This is not a full cell exclusion or a change to the
real DIRK14 interval **19–21**.

## 1. The original low grade payments

Use the [original full-eleven dispatcher](../dirk14-width-nineteen-full-eleven-dispatch/README.md)
and the [original M6 numerical spine](../dirk14-m6-original-low-core-exits/README.md),
§§1–2. These give \(C(2)\), the literal origin and terminal,
\(c_s=1,Ae_s=0,e_s\in E_7\), the true scalar model
\[
 e_s=G(c)+u_s+wS(c),\quad G=xD,\quad D=L_7'/56,\quad
 u_s\in U_f,\quad \deg S\le3,
\]
and ordinary exactness through degree thirteen. \(L_7\) is shifted
Legendre with \(L_7(1)=1\). Write \(\Lambda=\{0,1\}\cup D^{-1}(0)\).
The spaces
\[
   F_6=U_f\oplus w\mathcal P_2,\quad F_7=U_f\oplus w\mathcal P_3,
   \quad M_6=U_r\oplus q\mathcal P_3,\quad M_7^0=U_r\oplus q\mathcal P_4
\]
are actual; \(F_7=F_6+CF_6\). The numerical space
\(V=B_\infty=\operatorname{Ann}U_r\) has dimension eighteen,
is \(C\)-invariant, and is generated locally at each clock \(t\)
by the local unit \(1_t\), the local piece of \(U_f\), and the
literal restriction \(w_t\) of \(w\) to that block. The gauge of
\(w\) is Euclidean perpendicular to \(U_f\) locally. This does not
identify \(V\) with the true \(E_8,E_9\), or a coordinate algebra.
Both literal endpoint rows have all \(F_7\) entries zero.

For a real covector \(f\), \(\mu_f(t)\) means the sum of its **raw**
entries with clock \(t\), not a new physical weight. From actual
\(q\mathcal P_3\subset M_6\) against \(\mathcal P_7\) and
\(q\mathcal P_4\subset M_7^0\) against \(w\mathcal P_2\subset F_6\),
\[
 \sum_t t^j\mu_q(t)=0\ (0\le j\le10),\qquad
 \sum_t t^j\mu_{qw}(t)=0\ (0\le j\le6).
\]
In particular there are at least twelve nonzero \(q\) pools.
Each member of \(U_r\) kills the unit separately on every clock
(by \(C\) invariance and the all-ones test). It also kills \(V\)
and each localization of \(V\). For a localized \(u\in U_f\),
the actual \(bu\) belongs to \(M_6\) by the grade-six pairing.
Its \(q\) coefficient polynomial of degree at most three vanishes
on the at least eleven other nonzero pooled \(q\) clocks. It is
zero. Consequently \(bU_f\subset U_r\); likewise
\[
             bw=\ell+qR(c),\quad \ell\in U_r,\quad\deg R\le3.       \tag{1}
\]
Thus \(U_f\) is in the radical of the ordinary symmetric form
\(B(f,g)=\sum_i b_i f_i g_i\) on \(V\). No individual sign follows.

The space \(S_0=\mathcal P_6(c)+\mathbb R e_s\) is positive
eight-dimensional for \(B\). The true integral makes the scalar
seven-space positive. Also \(b_s=\int_0^1 xD(x)\,dx=1/56\)
and the squared evaluation-kernel norm of \(1\) on
\(\mathcal P_6\) equals \(49\) (the sum of \(2j+1,0\le j\le6\)).
The terminal Schur complement is \(1/56-49/56^2=1/448>0\).
\(B(S_0,F_7)=0\) by the literal endpoint and grades \(6+7=13\);
\(B(F_6,F_7)=0\) by the same paid total. In particular
\[
    D_0:=E_6+\mathbb R e_s=S_0+F_6
                 \ \subset \mathcal W:=F_7^\perp\cap V
\]
has dimension \(13\); \(S_0\) meets \(F_6\) trivially by positivity.

## 2. Live ordinary head pools: at most one genuine exceptional clock

Suppose \(\mu_{bw}\ne0\). By (1) there are at least nine distinct
nonzero \(\mu_{bw}\) pools: at most three of the at least twelve
\(q\)-pool clocks are zeros of \(R\). A member \(u+wp\) of either
pure band in the radical pairs to zero with all actual numerical
units \(1_t\in V\). The pairings are \(p(t)\mu_{bw}(t)\), so
\(p=0\). The \(F_6,F_7\) images in the nondegenerate quotient by
the radical have dimensions three and four. They are orthogonal
and both orthogonal to the positive eight-space. Hence the radical
has dimension \(r=2\) or \(3\), the complement of the positive
eight-space has dimension \(10-r\), and
\[
             \dim\mathcal W=18-4=14,\qquad
             \dim(\mathcal W/D_0)=1.                            \tag{2}
\]
Here the rank \(4\) is the true pairing rank of \(F_7\) in \(V\)
and not the number of nonzero raw ordinary weights.

* If a numerical headless block \(t\) has \(\mu_q(t)\ne0\),
  then \(1_t\in\mathcal W\) because \(U_f\) is in the radical and
  there is no local head. Both \(q\) and \(Cq\) kill \(D_0\) by
  the genuine terminal-zero \(M_7^0\) flag. Their restrictions
  to \(\mathcal W\) are proportional when the first is nonzero,
  by (2), and their ratio at \(1_t\) equals the actual clock \(t\).
  Thus **at most one headless clock** has a nonzero \(q\) pool.
  That clock must be a root of \(G\): localize the terminal
  identity and pair with \(q\); the terminal and local \(U_f\)
  terms are killed and there is no head term. This permits
  numeric zero, but not one even at a preterminal repeat.

* If some \(w_t\ne0\) has \(B(w_t,w_t)=0\), then \(w_t\in\mathcal W\):
  all local \(F_7\) entries are \(U_f|_t+\mathbb R w_t\).
  For any two distinct such blocks, the images of their
  \(w_t\)'s in \(\mathcal W/D_0\) are independent. Indeed any
  nonzero combination in \(D_0\) has norm zero by disjoint
  support. In \(D_0=S_0+F_6\) this forces its \(S_0\) part
  zero by positivity and isotropy of \(F_6\). An actual
  \(F_6\) head polynomial of degree at most two cannot be
  supported on at most two of at least nine head labels:
  it would vanish on all the other head labels by Euclidean
  local separation from \(U_f\). The same reasoning covers
  a combination supported at a single such block. This
  contradicts (2) if there are two blocks. Thus **at most
  one headed clock has zero local head norm**.

* These two exceptions cannot coexist. If their clocks are
  \(a\) headless and \(t\) headed, then \(q\) is nonzero on
  \(\mathcal W/D_0\) by its \(1_a\) value. Since the image of
  \(w_t\) in that quotient is nonzero, \(q(w_t)\ne0\).
  Comparing \(q,Cq\) on \(1_a,w_t\) forces \(a=t\), impossible
  since the two types are disjoint.

For all nonexceptional head blocks the exact identity
\(B(w_t,w_t)=R(t)\mu_{qw}(t)\) follows by (1) and
\(\ell(w_t)=0\). In particular \(\mu_{qw}\) vanishes on at most
one headed block in the live ordinary-head case, but that is not
a statement about any individual \(q_i\). Counting local trace
dimensions gives \(18=2+m+j_0\), where \(m\) is the number of
head labels (zero allowed) and \(j_0\) is the number of formal
clean labels, whose local unit is outside \(U_f+\mathbb R w_t\).
Both literal endpoints are formally clean irrespective of
numeric repetitions; every such label belongs to \(\Lambda\)
by the terminal equation. Hence **\(11\le m\le14\)**, and if
there is no headless nonzero \(q\) pool, then **\(12\le m\le14\)**.
In particular \(m=11\) requires one headless nonzero \(q\)-pool
and every local head norm nonzero. There are at most three formal
proper clean labels, or at most two if no headless pool. None of
these statements identifies an extra eigendirection with a true
grade-eight stage vector.

## 3. Zero ordinary head pools: exact eight-head and all-eight-clean geometry

If all numerical \(\mu_{bw}\) vanish, (1) and the twelve
\(q\)-pool labels give \(R=0\). Therefore all \(w_t\) lie in
the radical as well as \(U_f\), by \(C\)-invariance of \(U_r\).
Positivity of \(S_0\) gives \(m+2\le10\), while
\(j_0\le8\) and \(18=2+m+j_0\) give \(m\ge8\). This proves
\[
 m=8,\qquad j_0=8,\qquad
 \operatorname{rad}(B|_V)=U_f+\sum_t\mathbb R w_t .
\]
The form on \(V\) is positive semidefinite of rank eight,
not necessarily positive on the discarded physical direction.
The actual local terminal equation paired with \(b\) gives
\(G(t)\mu_b(t)=0\) off the terminal clock since
\(bu_s,bw\in U_r\) have zero pools. At \(1\) the ordinary
pool is \(b_s\). The true scalar moments through degree
seven therefore identify precisely the fixed Lobatto rule
on \(\Lambda\), with strictly positive masses (test the
endpoint and interior squares through degree thirteen).

Here the cubic factor can be fitted without any guessed sum.
Indeed the localized terminal paired with \(q\) gives
\(G\mu_q+S\mu_{qw}=0\) at all clocks, including at one.
If \(\mu_{qw}=0\) then \(\mu_q\) would use only seven roots
of \(G\), impossible. Its seven moment equations at the eight
heads of simple monic hull \(K\) therefore give
\(\mu_{qw}(t)=\eta/K'(t)\) on every head, \(\eta\ne0\).
Also \(S\ne0\). Let \(J=\gcd(K,G)\) be monic, of degree \(e\).
At a common root, the terminal (which is not at that block)
and the local actual head/core independence give \(S(t)=0\),
so \(J\mid S,\ e\le3\). The full support of \(\mu_q\) is
contained in the simple hull \(\mathcal H=GK/J\).
The first eleven moments bound its barycentric numerator
over \(\mathcal H'(t)\) by \(3-e\). At the \(8-e\) off-\(G\)
head labels the terminal equation fixes that numerator
to \(-\eta S/J\); polynomial uniqueness gives everywhere
\[
 \mu_q(t)=-\eta\frac{(S/J)(t)}{\mathcal H'(t)}.
\]
At shared roots this is equivalently
\(-\eta S'(t)/(G'(t)K'(t))\), with no division by a vanishing
shared factor. A zero numerator is allowed.

The one-dimensional reverse core is supported at one clock
\(\theta\). Outside that clock the local \(V\) is the full raw
coordinate space. Thus at \(t\in\Lambda,\ t\ne\theta\) exactly
one raw ordinary weight is nonzero and positive, and off
\(\Lambda\) all ordinary weights vanish except possibly at
\(\theta\). If \(\theta\notin\Lambda\) and its raw weight
block is nonzero, \(b|_\theta\) is a nonzero multiple of
the localized invariant axis by the terminal equation.
For every \(f\in V|_\theta\) the literal product \(b|_\theta f\)
belongs to the same line, because the local unit, \(w\) and
\(U_f\) span this trace and each weighted product has this
property. Therefore all \(f\) are constant on the actual
\(b\)-live subset. Its dimension under restriction of the
single hyperplane \(V|_\theta\) is both one and the number
of these live entries minus one. There are exactly two
such entries, on equal full low profiles, with opposite
nonzero ordinary weights. This is a physical restriction at
that clock, not equality of all higher rooted grades.

## 4. Independent true nonlocal-d consequence

The actual reflected cubic is either localized in \(U_r\)
or has nonzero \(q\) coefficient by the original lower cap.
If it is not localized, comparing the actual ranks and
\(d,Yd,Y^2d\) gives \(M_4=d\mathcal P_1,\ M_5=d\mathcal P_2\):
each product head is independent on the at least twelve
nonzero numerical \(d\)-pool labels, which have the same
support as the \(q\) pools. In particular \(M_5\cap U_r=0\).

In the zero \(\mu_{bw}\) branch, the actual cap
\(F_5\subset U_f+w\mathcal P_1\) then gives \(bF_5=0\)
literally: its image is both in \(U_r\), since \(bU_f,bw\)
are, and in \(M_5\) by grade. At \(f_5=4\) this also gives
\(bU_f=bw=0\) pointwise, so every raw ordinary-live row is
clean and on the fixed grid. Even with nonzero \(\mu_{bw}\)
at \(f_5=4\), one has \(bU_f=0\) and \(bw=dR_1\) with
\(R_1\) affine or constant: \(w,Cw\in F_5\) pay both
\(bw,bCw\in d\mathcal P_2\), and comparison of the two
polynomials on the at least twelve support labels cuts the
degree to one. Consequently at least eleven numerical \(bw\)
pools are nonzero in that subcase. No saturation is used
in §§1–3. The zero-\(bw\) local-\(d\) exclusion and the
remaining nonlocal and live-bw chronology are separate.

## Replay

`bash replay.sh` and `bash replay.sh direct` pin the true rank
inputs and check the Schur and finite dimension ledger using
independent rational Gram realizations. A separate exact
barycentric example checks both common-root residues and the
full moment budgets. These arithmetic checks do not substitute
for the mathematical physical-pairing argument. No Lean or whole
tableau claim is made by this packet.
