# A true tail collision in a regular order-twelve F11 continuation

This proves a **scoped impossibility**, not a bound on arbitrary
nineteen-stage explicit Runge–Kutta methods. It applies to the
five-evaluation, two-mode F11 attachment used in the
[four-bad order-ten witness](../erk12-f11-four-bad-aligned-order10)
on any real mesh satisfying the following literal conditions:

* eight distinct raw clocks avoiding the five distinct old
  evaluation sites, all eight individual raw ordinary weights
  nonzero, and the canonical first actual row \(\lambda B=\lambda T\);
* old ordinary support on those five sites, including the site
  \(0\) in the list; the ordinary scalar rule is exact through
  degree eleven and the true safe source test contains
  \(E(K_5P_4)\) at cost two, as in this attachment;
* the **actual eligible source ranks** through sizes eight and
  nine are respectively five and six, with the genuine unary
  and marked recursion of this attachment. These ranks are
  checked at the published control, and are hypotheses for other
  movable meshes.

Under these conditions ordinary order twelve is impossible.
The proof includes both exceptional ratio loci and all divided
true-tail guards. It does not apply to a noncanonical first
row, a changed eligible rank, or arbitrary repeats or
raw evaluation contacts.

## 1. Why the actual rooted ranks give the short row budget

In physical chronological raw order index the rows \(0,\ldots,7\).
Put \(T_i=1-c_i\) and
\(d=\lambda TB-\lambda T^2/2\).
Strictness at the canonical live terminal gives \(c_7=1\);
the physical \(d\) is zero there and nonzero at the distinct
live penultimate donor. Put
\(\omega_i=d_i/\lambda_i\), and normalize reflected clocks
by \(a_0=T_6\ne0\):
\[
        t_i=T_i/a_0,\qquad
        w_i=\omega_i/a_0^2,\qquad
        M_{ji}=\lambda_j B_{ji}/(\lambda_i a_0).
\]
The normalized values are \(t_7=w_7=0\),
\(t_6=1,w_6=-1/2\), and \(M_{ji}=0\) for \(j\le i\).
These are changes of units of the **actual** row reads.
They do not combine any physical donors.

Here is the role of the rank hypotheses.
For a true subtree \(\tau\) write \(h_\tau\) for its
nominal derivative polynomial minus its old decoded profile,
\(e_\tau\) for the raw stage deviation, and \(f_\tau=E h_\tau+e_\tau\).
The genuine marked unary output equations give
\((\lambda T^jB-\lambda T^{j+1}/(j+1)) f_\tau=0\)
for \(7\le|\tau|\le11-j\).
To check this, first use scalar quadrature and the two true
pure actuator moments on the old-cardinal values of the
unary bracket. Subtract the lower marked output and use
the exact Fubini identity
\(\int T^j I h=\int T^{j+1}h/(j+1)\).
The leaf marks are linear combinations of the actual
unmarked and marked rooted conditions. At each old output
site the evaluation of the decoded polynomial is literal.

Also \(d T^j B\) annihilates the actual eligible sources
through size \(9-j\), for \(j=0,1\).
Indeed the original unary identity is
\[
     f_{[\tau]}=B f_\tau+F(h_{[\tau]}-Ih_\tau),\qquad
     F(h)=Eh+\sum_\alpha U^\alpha
                         (q_\alpha\Phi_{\tau,F})
\]
on this bracket, whose bad-site cardinal values are exactly
the two old physical primitive modes.
The polynomial bracket has degree at most six and lies
in \(K_5P_1\) after subtracting those four old cardinal
pieces. It is killed by the paid \(dT^j\) tests.
For \(j=1\), the extra mark on \(f_{[\tau]}\) is obtained
by adding a real leaf at the root; its decoded difference
from simple clock multiplication lies in \(E(K_5P_1)\),
also already killed. This derives the two reads before
any assumption about a nominal tail recursion.

The safe cost-two annihilator makes
\(d_i=p(c_i)/(K_5(c_i)N'(c_i))\), \(p\in P_2\),
on the eight distinct off-site raw clocks, and \(p(1)=0\).
Thus there is at most one nonterminal zero of \(d_i\).
Multiplying \(d\) by clock polynomials of degree at most
one or two supplies independent covectors on the literal
eligible source spaces through sizes nine and eight.
That they annihilate follows by the same real leaf-mark
transfer (the allowed source size drops by the number of
added leaves), including its safe \(K_5\) correction.
Independence follows from the distinct raw labels and at
least six nonzero components. By the given ranks six and
five respectively these are the entire annihilators.
Therefore there are polynomials \(q_2,l_0\) of degree
at most one and \(q_3,l_1\) of degree at most two, and the
following are **necessary actual reads** at each donor \(i\):
\[
\begin{array}{rl}
 \sum_{j>i} M_{ji}t_j
       &=t_i^2/2+w_i,\\
 \sum_{j>i} M_{ji}t_j^2
       &=t_i^3/3+w_iq_2(t_i),\\
 \sum_{j>i} M_{ji}t_j^3
       &=t_i^4/4+w_iq_3(t_i),\\
 \sum_{j>i} M_{ji}w_j
       &=w_i l_0(t_i),\\
 \sum_{j>i} M_{ji}w_jt_j
       &=w_i l_1(t_i).
\end{array}                                                     \tag{1}
\]
In particular the proof does not need to assume a nominal
quartic donor action or the rank at size seven.

## 2. Genuine first gate and all ratio guards

Use \(a=t_5,\ u=w_5,\ b=t_4\), naming these scalar
variables separately from the ordinary output weights.
The terminal 0 and nonunit 1 are different from \(a,b\),
which are also distinct from each other.
If \(u=0\), the actual \(w\)-read in (1) on donor 5
forces its only nonterminal receiver tap to vanish,
contrary to its \(t\)-read \(a^2/2\ne0\).
If \(w_4=0\), its \(w\) and \(wt\) reads force both
nonterminal receiver taps to vanish (their matrix has
determinant \(u(-1/2)(1-a)\ne0\)), contrary to
the \(t\)-read \(b^2/2\ne0\). Thus both used weights
may be divided, even if an earlier donor is dark.

Let
\[
 A=-\frac{a^2+2u}{2a(a-1)},\qquad
 C=\frac{a+2u}{2a(a-1)},\qquad r(t)=At+Ct^2.
\]
This is the exact interpolation of the two receiver
ratios \(w=r(t)\) at \(t=a,1\).
The actual reads at donors 6 and 5 fix \(q_2,l_0\)
by affine interpolation:
\[
 q_2(1)=\tfrac23,\quad l_0(1)=0,\quad
 q_2(a)=\frac{a^2/2+u-a^3/3}{u},\quad
 l_0(a)=-\frac{a^2/2+u}{2u}.
\]
The first required compatibility at donor 4 is
\[
 w_4D(b)=N(b),\quad
 D(t)=l_0(t)-A-Cq_2(t),\qquad
 N(t)=At^2/2+Ct^3/3.                                    \tag{2}
\]
If \(A,C\ne0\), the only possible nonzero root of
\(N\) is \(r_*=(3a^2+6u)/(2a+4u)\). The exact quotient
check in the replay shows
\[
 D(r_*)=
 \frac{(a^2+2u)(-a^2+4au-6u)(3a^2-2a+2u)}
      {24au(a-1)^2(a+2u)} .
\]
The last two numerator factors vanish only at
\(r_*=a\) or \(r_*=1\), respectively. Thus \(D(b)=0\)
cannot be compatible with (2) at the distinct nonzero
\(b\). In the \(A=0\) or \(C=0\) branches below,
\(D(b)\) is respectively \(b/3\) or \(b/2\), also nonzero.
So (2) genuinely determines \(w_4\) in all cases
that can pass original (1). No simultaneous-zero
affine-denominator branch has been removed silently.

## 3. Exact collision of the next donor

Assume \(A,C\ne0\). Put
\(U(t)=(t-1)(t-a)(t-b)\).
The moment pivots \(t,t^2\) on the two distinct
nonzero receivers of donor 4 determine its two true
nonterminal taps. Its returned \(q_3,l_1\) values
together with donors 6 and 5 give their required
quadratic interpolation. For donor 3 choose the moment
pivots \(t,t^2,t^3\) on \(1,a,b\); they are invertible
by distinctness and nonzero labels. Express the two
other receiver functions \(w,w t\) in those three
moments. The two remaining original equations have
form \(N_j(t)+wD_j(t)=0\) with opposite sign for
the required nominal term if one changes convention.
Eliminating \(w\) gives the exact unreduced cross
\[
        \mathcal C(t)=\mathcal K\,t^2(t-1)(t-a)(t-b)^2,\qquad
 \mathcal K=\frac{(a+2u)(a^2+2u)^3}
                  {8a(a-1)F_b\,D_b},
                                                               \tag{3}
\]
where
\[
  F_b=-3a^2+2ab+4bu-6u,\qquad
  D_b=12 a u(a-1)^2 D(b).
\]
The replay expands the **actual five chronological reads**,
including the exact solved donor-4 taps, in the rational
function field on \(a,u,b\) and checks this full identity.
Because \(b\ne0\), \(F_b\) is a nonzero multiple of
\(N(b)/b^2\); equations (2) and \(w_4\ne0\) show it
is nonzero. All denominators in constructing the actual
tail are guarded (the only new pivots are the stated
Vandermondes). Thus (3) specializes at every real regular
triple, even if some intermediate explanatory ratio
in the next paragraph happens to vanish.

Here is an algebraic explanation for the extra \(t-b\)
factor. Set \(\pi=t(t-1)(t-a)\) and write
\(N-rD=c_*\pi\). From the coefficients,
\(D(0)=-c_*a/A\), \(D'=1/3-c_*/C\), and
\(A/6+c_*(a+1+A/C+Ca/A)=0\).
With \(k_*=c_*/D(b)\), the two receiver interpolants on
\(1,a,b\) are \(r+k_*\pi\) and \(tr+k_*b\pi\).
Write the primitives divided by \(t^2\) as
\(\widehat N_0=\widehat N+k_*\widehat P\) and
\(\widehat N_1=\widehat W+k_*b\widehat P\), where
\(\widehat N=A/2+Ct/3\),
\(\widehat W=At/3+Ct^2/4\), and
\(\widehat P=a/2-(a+1)t/3+t^2/4\).
On the dense regular locus where \(r_*\) is not a
receiver, the two quadratic \(D_j\)'s interpolate
\(\widehat N_jD/\widehat N\) on those nodes.
Dividing by the affine \(\widehat N\) and interpolating
its reciprocal shows that the cross after \(t^2U(t)\)
is proportional to
\[
 \bigl(\widehat N_0(r_*)\widehat N_1(t)
           -\widehat N_1(r_*)\widehat N_0(t)\bigr)/(t-r_*).
\]
The extra zero at \(b\) follows directly from
\[
  \widehat N D+c_*\widehat P
   =\gamma t(2A+Ct),\qquad \gamma=\tfrac19-c_*/(12C).
\]
Indeed at \(r_*\) this gives
\(c_*\widehat P(r_*)=-12\gamma\widehat W(r_*)\);
at \(b\), use
\(\widehat W(b)-b\widehat N(b)=-b(2A+Cb)/12\).
This explains the double \(b\) factor independently of
the expanded coefficient and is also checked symbolically.
The full identity (3) covers the specialization
\(r_*=a\) or \(1\), where this explanatory divided form
need not be used.

The original donor 3 is distinct from \(0,1,a,b\).
Its cross in (3) cannot vanish, a contradiction.

## 4. The two exceptional response loci

The numerator vanishes only if \(C=0\) or \(A=0\).
The case \(C=0\) gives \(u=-a/2\) and
\(l_0(t)=(t-1)/2\). Subsequently, if all later
ratios are \(w_j=-t_j/2\), the original \(w\)
read in (1) is \(-1/2\) times the \(t\) read:
\[
       w_i(t_i-1)/2=-(t_i^2/2+w_i)/2 .
\]
Every nonterminal label has \(t_i\ne0\), so
\(w_i=-t_i/2\). This proves the relation backwards on
every earlier actual donor, with no division by a
variable weight or assumption on signs.

The case \(A=0\) gives \(u=-a^2/2\),
\(l_0=0,\ q_2(t)=2t/3\). Subsequently if all later
\(w_j=-t_j^2/2\), the original zero \(w\)-read is
\(-1/2\) times the \(t^2\)-read in (1). So
\(t_i^3/3+2t_i w_i/3=0\), i.e.
\(w_i=-t_i^2/2\) by \(t_i\ne0\).
This again propagates backwards on the actual physical
donors. Both initiations at 6 and 5 are from the
displayed original affine interpolations.

Back in physical units \(d=\lambda\omega\) is now a
nonzero multiple of \(\lambda T\) or \(\lambda T^2\).
Write \(K_5=X L_4\), where \(L_4\) is the real monic
polynomial of the four other old evaluation sites.
The genuine safe size-ten test \(d E(K_5 L_4)=0\)
would give respectively
\[
        \int_0^1 X(1-X)L_4(X)^2\,dX=0
               \quad\text{or}\quad
        \int_0^1 X(1-X)^2 L_4(X)^2\,dX=0.
\]
Indeed the old sites vanish in \(K_5\) and the true
scalar rule is exact through degree eleven; the overall
nonzero factor may be canceled. Each integral is strictly
positive: its continuous weight is positive on \((0,1)\)
and the monic polynomial is not identically zero.
No positivity of discrete weights, no sorted clocks,
and no interior assumption on any discrete site enters.
This closes both exceptional numerator loci.

## Replay

Use Python 3 and SymPy, with RK_RESEARCH_DIR for an
out-of-tree replay. This independently checks the full
rational identity, first denominator factorization,
clean double-factor algebra, and exceptional normalized
recurrences. It does not use a near-root or numerical
matrix rank as a proof.

    sha256sum -c MANIFEST.sha256
    python3 -B verify.py | cmp - verify.log
