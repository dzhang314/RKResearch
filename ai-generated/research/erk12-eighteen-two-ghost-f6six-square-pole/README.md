# Square leakage and the saturated terminal-pole reduction for the literal \(2/3\) ghost frame

**Scope.** Work over the reals with a strict eighteen-stage ordinary
order-twelve tableau with exactly two zero output weights.
Assume \(f_6=6\), the genuine \(F_6\) is noninvariant, \(r=3\),
the aligned full backward rank \(bA=b(I-C),\ \dim L_5=5\),
and the residual \(F_3=G=\ker B\).
Then the ghosts are literal physical \(2,3\).
This note excludes every way its three genuine square shifts can
escape the usual clock band except a **clock-invariant numerical
\(E_8\)**, and sharply classifies that exception by the fixed terminal
polynomial. A saturated common-root case remains. No claim is made
about unrestricted width eighteen or the other two-zero charts.

Use grade = rooted size minus one, \(B=\operatorname{diag}(b)\),
\(c=A1,\ C=\operatorname{diag}(c)\), and \(J\) for primitive from
zero. The [full-backward small-core packet](../erk12-eighteen-two-ghost-f6six-full-backward/README.md)
gives
\[
\begin{split}
 U&=G=\langle e_2,e_3\rangle,\qquad F_3=G,\qquad f_4=4,\\
 F_4&=G+wP_1(c),\quad F_5=G+wP_2(c),\quad F_6=G+wP_3(c),\\
 E_6&=P_6(c)\oplus F_6,\quad W=\operatorname{Ann}(E_6)=L_5,
       \quad \dim W=5,\quad W \text{ not invariant}.
\end{split}
\]
Here \(P_j\) is the scalar space through degree \(j\).
Gauge \(w\) to zero at both actual ghosts; it is already
zero at the living physical origin and terminal.
At least ten distinct living numerical labels are head-active
(\(w_i\ne0\)) by the terminal head-pool result of that packet.
Write \(\lambda=Bw\).
The terminal is the true literal \(e_{18}\in E_6\) at clock 1,
with model \(F=X D_5\), where
\[
D_5=132X^5-330X^4+300X^3-120X^2+20X-1,\qquad D_5(1)=1.
\]
Thus
\[
                    F(c)=e_{18}+g_6+wQ(c),\qquad
                     g_6\in G,\ \deg Q\le3.
\]
On every actual living head \(F(c_i)=w_iQ(c_i)\).
The true \(F_6\) is zero at every living dormant (\(w_i=0\)).
No fit is assumed at a head with \(Q(c_i)=0\).

## 1. The genuine ghost tap and exact comparison band

Let \(\theta=c_2\), \(\tau=c_3\), \(q=c_4\),
\(d=Ac-c^2/2\), and \(\delta=d_3/d_2\).
The genuine \(Ad\) is ghost-supported and the two low
scalar primitives are exact on living rows. Hence
\[
 A_{i2}=-\delta A_{i3}\quad(i\text{ living}),\qquad
 2(\tau-\delta\theta)A_{43}=q^2,\quad
 3(\tau^2-\delta\theta^2)A_{43}=q^3 .
\]
The original row 2 has \(\theta\ne0\).
If \(q=0\) and \(\tau\notin\{0,\theta\}\), the two
scalar moments force both actual ghost taps into row 4
zero. If \(\tau=0\), then \(d_3\ne0\) by origin
nonduplication and the defect and first moment do the same.
If \(\tau=\theta\), then \(d_3\ne d_2\) by row-2
nonduplication and the same conclusion follows.
As row 4 would then duplicate the origin, \(q\ne0\).
Both \(A_{43}\) and \(\tau-\delta\theta\) are nonzero,
and \(2q(\tau-\delta\theta)=3(\tau^2-\delta\theta^2)\).
The companion checks that cleared identity before cancellation.
The genuine \(v=Ae_3\in F_4\) is identically zero
at both raw ghosts by strictness and equals \(wR_1(c)\)
for a nonzero affine-or-constant \(R_1\), with \(R_1(q)\ne0\).
Thus all raw ghost taps into a living dormant vanish.
This is a literal rank-one tap constraint, not an
identification of the two ghost probes or their clocks.

Put
\[
 \mathcal E_j=E_6+CE_6+\cdots+C^{j-6}E_6
             =P_j(c)+G+wP_{j-3}(c).
\]
The true terminal relation marked by \(C-I\) gives
the nonzero degree-seven scalar relation
\[
 H(c)=g+w(X-1)Q(c),\qquad H=(X-1)XD_5,\quad g\in G .
\]
Here and below a polynomial multiplier on a vector
means pointwise evaluation. This relation and its
two successive shifts bound the ranks of
\(\mathcal E_7,\mathcal E_8,\mathcal E_9\) by \(14,15,16\).
The bounds are all attained. The first increment
follows from noninvariance of \(W\).
For the next two, the annihilators of
\(\mathcal E_7,\mathcal E_8\) contain \(\lambda\)
because \(\lambda P_2(c)\subset W\).
Neither annihilator can be invariant: the first has
rank at most four, but diagonal projection of the
at-least-ten distinct active labels of \(\lambda\)
would give ten independent localized rows.
The formal numerical relations are therefore
exactly the appropriate successive shifts of \(H\),
whose distinct scalar degrees give the full
dimensions \(1,2,3\) of those relation spaces.
This is not an assertion that the actual grades
seven and eight have no extra directions.

## 2. A terminal-zero one-shift leakage lemma

Put \(K=\mathcal E_8\), \(L=\mathcal E_9\).
Suppose \(z_0,Cz_0\in F_8\cap K\) and both
vanish at the physical terminal.
In the true comparison representation of \(K\),
write their scalar parts as \(Xg_0,Xg_1\).
The anchor at the actual origin and the four
ordinary moments through degree three are paid,
because all head and core terms used in \(K\)
are truly through grade eight. The terminal
also gives \(g_i(1)=0\) as every comparison pure
head and core is zero there.
Remove the two numerical relations \(H,XH\)
to reduce the scalar parts to degree at most six,
without changing either endpoint or those moments.
Then \(g_i\in\langle J_4,J_5\rangle\), where \(J_j\)
is monic for weight \(X\,dX\).
Comparison in \(L\) gives
\(g_1\equiv Xg_0\bmod (X-1)D_5\).
The degree-six polynomial \((X-1)D_5\), up to
normalization, is \(J_6+\alpha J_5\) by its
five \(X\,dX\) moments. Thus multiplication of
\(J_4\) by \(X\) has its nonzero \(J_3\)
subdiagonal after reduction, whereas \(J_5\)
stays within the two-plane.
It follows that \(g_0\) must be a multiple of
\(J_5\). But \(J_5(1)\ne0\) (all its roots are
interior, by positive orthogonality), and the
terminal anchor kills that multiple.
The congruence then gives \(g_1=0\).
Hence both numerical reads are purely in
\(G+wP_5(c)\).
Unlike the general two-successive-shift test,
this only needs one shift because of the actual
terminal anchor.

## 3. All square escape except invariant \(L=E_8\) is impossible

Take \(z=w^2\). Its first two actual clock shifts
\(Cz,C^2z\) are also in \(F_8\) by distributing
the factors across the genuine \(w,Cw\in F_4\).
All three are terminal-zero, and zero separately
on both raw ghosts.

If \(z,Cz\in K\), the preceding lemma gives
\(w^2=wP(c)\) with \(\deg P\le4\);
both ghost coefficients vanish and degree
four follows by comparing \(C\)-shift coefficients
on ten living marks. Thus the actual \(w\)
fits \(P\) on all living heads and \(F=PQ\)
polynomially. The first genuine input
\(M(c)(P(c)-w)\), clearing both ghost axes,
where \(M=X\) if \(P(0)\ne0\) and \(M=1\) otherwise,
is through grade five. At its first nonzero read
all \(F_6\) vanish and strictness demands
\(J[MP](x)=0\) for an omitted \(D_5\) root or \(x=1\),
contrary to the
[fixed omitted-factor check](../erk12-eighteen-six-pure-surplus/README.md#2-low-degree-multipliers-and-a-one-primitive-fixed-factor-gate).

If \(z\notin L\), the actual \(E_8\) is
\(K+\mathbb R z\) because its upper bound is sixteen,
and \(E_8\cap L=K\).
For some real \(\rho\) we have \(p=(C-\rho)z\in K\).
Then \(Cp\) lies both in \(E_8\), by the two
paid square shifts, and in \(L\), so \(Cp\in K\).
Both are genuine terminal-zero \(F_8\) pures.
The same lemma now yields
\[
            (C-\rho)w^2=wP(c),\qquad \deg P\le4,\qquad
                   (X-\rho)F=PQ
\]
by comparing on the actual head. The polynomial
\(P\ne0\) as the head uses more than one numerical
label. Put \(R_0=X-\rho\).
If \(R_0\nmid P\), then \(P\mid F\) and the
whole head fits \(P\) using the true read \(wR_0\).
If \(R_0\mid P\) and \(R_0\nmid Q\), use \(w\)
fitted by \(P/R_0\mid F\), including at the
effective root via the actual terminal identity
\(F=wQ\) on all head rows. If both contain \(R_0\),
simplicity of \(F\) forces each to contain it
exactly once, and \(P\mid F\), so use \(wR_0\).
The selected read has its first clock mark
genuinely through grade five, since
\(w,Cw\in F_4\) and \(C^2w\in F_5\).
Hence the same fixed omitted primitive closes
all three fit choices. No fit at a vanished
quotient was assumed.

Finally if \(z\in L\setminus K\), or if
\(z\in K\) but \(Cz\notin K\), then \(E_8=L\).
If \(L\) were not invariant,
\(L\cap C^{-1}L\) would have dimension at most
fifteen and contains \(K\), so equals \(K\).
But in the first case \(z,Cz\in L\)
with \(z\notin K\); in the second case
\(Cz,C^2z\in L\) with \(Cz\notin K\).
Both contradict that preimage dimension.
Thus the sole remaining branch has
\(E_8=L\) actually invariant, of rank sixteen.

## 4. The two duplicate directions and the rational head budget

In that branch the actual living restriction of \(L\)
is \(P_\infty(c_L)+wP_\infty(c_L)\) of rank fourteen:
diagonal interpolation follows from invariance.
Because actual \(z=w^2\) is in \(L\), at every living
clock there are at most two different \(w\)-amplitudes
(the square is affine in \(w\) on that fibre).
Thus this rank counts precisely the actual
distinct living \((c_i,w_i)\) features, not
the number of physical rows, and the living
annihilator is spanned by within-feature
coordinate contrasts.
In particular
\[
 K_2=\operatorname{Ann}(E_8)=L_3
\]
is invariant of rank two, supported on at most
two repeated cohorts (two pairs or a triple).
Its outgoing paid Hermite gain implies
\(\dim L_4=4\) and the actual \(E_7=\mathcal E_7\).
Also
\[
             W=K_2\oplus\lambda P_2,\qquad
             L_4=K_2\oplus\lambda P_1.
\]
Indeed the known localized \(K_2\) has zero
support on all but at most two numerical labels;
\(\lambda P_2\) uses a polynomial on at least
ten marks, hence the intersection is zero.
The indicated paid rows already account for
the full two ranks.
Both raw ghost axes stay present, independently
of these living feature contrasts.

Write \(N\) for the distinct living head labels.
Both literal living endpoints are head-zero;
each adds one feature beyond this \(N\), even
if some other peer shares its clock. Thus \(N\le12\).
Let
\[
         P=\gcd(F,Q),\quad s=\deg P,\quad
         S=F/P,\quad R=Q/P
\]
with monic \(P\), so \(R,S\) are coprime.
A bad common-root label means an active
head clock at which an actual \(w\) read
fails \(R(c_i)w_i=S(c_i)\).
Let \(E\) be the monic hull of those labels
and \(e=\deg E\le s\).
On every other head the actual rational
fit is \(w_i=S(c_i)/R(c_i)\) with \(R(c_i)\ne0\).
In particular this keeps any fitted peer
at a multiple denominator clock only if the
literal \(R\) read is nonzero.

The **paid numerator lift** is
\[
                    R P_5+S P_2=P_{8-s}.
\]
The intersection has dimension \(s\), since an equality
\(Rp=S q\) gives \(p=S f,\ q=R f\) with
\(\deg f\le s-1\); the degree bound on \(q\) is
not stronger as \(\deg Q\le3\).
Thus the two spaces span the indicated dimension
\(9-s\), in the stated degree room.
Consequently every numerator of degree \(\le8-s\)
has a true grade-five lift \(p(c)+wq(c)\)
which equals that numerator divided by \(R(c_i)\)
on every nonbad head.
Test it by the genuine \(F_6\) pure
\(w E(c)c^j\), \(0\le j\le3-e\).
All bad heads are individually killed by \(E\).
Thus the ordinary pooled weighted vector
\(b_i w_i E(c_i)/R(c_i)\) on \(N-e\) good head
labels has zero moments through \(11-s-e\).
If \(N\le12-s\), Vandermonde kills all these
first pools and needs at least \(2(N-e)+e\)
living head rows. This exceeds sixteen because
\(N\ge10,e\le3\).
Therefore \(N\ge13-s\); in particular \(s=0\)
is entirely excluded in the invariant case.

## 5. A fixed density forces the origin root and exact saturation

For \(s\ge1\), the literal contrast
\(Z=S(c)-wR(c)\), with both raw ghost reads cleared,
is through grade five: \(\deg S=6-s\le5\) and
\(\deg R\le2\). Its ordinary moments give the
signed density \(S\) through degree six.
On living rows it can read nonzero only at
the common roots and the literal terminal.
Indeed on off-head living nonterminal rows
\(F(c_i)=0\); away from common roots
that forces \(S(c_i)=0\). All other
heads away from common roots fit \(R w=S\).
The true seven-node positive Lobatto quadrature
integrates these density moments
(\(\deg S+6\le11\)).
By scalar interpolation of the \(s+1\) possible
density labels, we obtain
\[
          \sum_{c_i=\rho,\ {\rm living}} b_i Z_i
                  = W_\rho^{\rm Lob}\,S(\rho)\ne0
         \quad\text{for every root }\rho\text{ of }P.
\]
For completeness the positive rule follows
by division of polynomials through degree eleven
by \(X(X-1)D_5\) and \(X(1-X)\)-orthogonality
of its interior hull. Its weights are nonzero:
use \(X(1-X)(D_5/(X-\rho))^2\) at an interior
node, or \(XD_5^2,(1-X)D_5^2\) at either endpoint.
Here \(S(\rho)\ne0\) because \(F\) is squarefree.

If the head reads at a common label are all
uniform and bad, their ordinary head pool vanishes.
To see this, let \(M_1,M_2\) denote the first and
square head pools at all \(N\) labels, and form their
barycentric numerator polynomials \(P_1,P_2\)
by multiplying each value by the derivative of the
full head hull. Their degrees are at most \(N-10,N-7\)
by the true degree-eight/degree-five zero moments.
The actual head identity gives \(QP_2=FP_1\):
both sides have degree \(\le N-4\) and agree on
all \(N\) labels. Cancel \(P\), obtaining
\(RP_2=SP_1\). At a uniform bad label,
\(M_2=w_\rho M_1\) and
\(R(\rho)w_\rho-S(\rho)\ne0\), so \(M_1=0\)
and the ordinary head pool is zero.
This handles even a repeated root of \(Q\) with
\(R(\rho)=0\); no division there was used.

Consequently each nonzero common root consumes
an extra **feature** beyond the \(N\) primary heads
and the two dormant endpoints. With at least two
distinct nonzero head amplitudes it already does
so. If there is only a uniform bad head amplitude,
its zero ordinary pool supplies no \(Z\) density,
so a living dormant feature at this clock is
necessary. If all heads fit (or there are no heads
there), the same living dormant is necessary.
The only common root which can reuse an already
counted endpoint feature is 0, because \(F(1)\ne0\).
Hence
\[
                  N+s+2\le14+\mathbf1_{Q(0)=0}.
\]
Combining with \(N\ge13-s\) forces \(Q(0)=0\)
and \(N=13-s\). Counts are saturated:
all nonendpoint living dormants sit at common
roots, and every nonzero common root supplies
exactly one extra feature. There are still only
two extra physical duplicate copies globally.
In addition all good head first pools are nonzero:
the above weighted numerator moments on
\(13-s-e\) distinct good labels have a
one-dimensional barycentric kernel, with each
coordinate nonzero in its nonzero vector.
The vector cannot be zero by the same physical
\(2N-e>16\) count.

If some nonzero common root is **not bad** (no
actual head fails its canceled ratio there), there
is one more direct exit. Use the actual contrast
\(M(c)E(c)(S(c)-wR(c))\), with both raw ghost
reads cleared. Choose \(M=X\) if \(ES(0)\ne0\)
and \(M=1\) otherwise.
At least one nonzero common factor has not been
reinserted in \(E\). If an extra \(X\)-mark is needed,
the common root 0 is also not in \(E\), so two
factors have not been reinserted.
Thus both its nominal scalar degree and head
coefficient degree respect the true \(E_5\)
budget (the latter is at most two).
It is zero on all living heads and on all
zero-clock dormants. At its first nonzero
dormant \(x\), the exact primitive of
\(M E S\) must vanish.
But \(ES\mid XD_5\);
if \(M=1\) remove a factor \(X\) in applying the
fixed gate, and the remaining factor has degree
at most four. This contradicts the fixed
omitted-factor test.

The surviving case in this packet is therefore
\[
 \begin{gathered}
 E_8=\mathcal E_9\text{ invariant of rank }16,\quad
 L_3=K_2\text{ the two duplicate contrasts},\\
 s\in\{1,2,3\},\quad Q(0)=0,\quad N=13-s,\quad
 \text{every nonzero common root is a true nonfitting head pole}.
 \end{gathered}
\]
The root 0 may itself be nonfitting. The two
duplicate contrasts and the exactly saturated
feature census are genuine, but do not by
themselves pay deletion of an output stage.
No claim is made that the last saturation is
unrealizable. The companion checks the cleared
literal ghost tap and feature-count implications;
the fixed arithmetic is cited at its exact
factor and primitive budgets.

