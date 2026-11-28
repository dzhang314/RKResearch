# Removing scalar symmetry from the two-copy DIRK12 construction

This is an exact reduction of the **regular two-copy eighteen-stage
architecture**, not an order-twelve witness or a new stage bound.
There are ten old rows and ten reverse rows, with two genuine
whole-row copies. The old decoder has residual rank three on
size-seven trees. The reverse scalar nodes are \(0,1\), six distinct
proper body clocks \(C\), and three distinct proper head clocks.
The scalar origin is scored on old row zero. All eleven clocks
are distinct over the coefficient field. Nothing below imposes
reflection symmetry on the scalar grid. See the
[characteristic-thirteen control](../dirk12-two-copy-eleven-scalar-control/README.md)
for an actual tableau in this architecture.

## Scalar head coordinates and actual weights

Let \(I\) denote integration from 0 to 1, \(Y=1-X\), and
\(B=\prod_{c\in C}(X-c)\). The signed body offsets
\(\boldsymbol\Delta\) have moments
\[
 \sum_{c\in C}c^j\Delta_c=-I(X^jY^3)/6\qquad(1\le j\le8).
\]
Equivalently, on the six body nodes the weights
\(c\Delta_c\) are interpolatory for \(-XY^3/6\) and the
two extra conditions are \(I(XY^3B)=I(X^2Y^3B)=0\).
Write \(M_j=I(XBY^j)\). In particular \(M_3=M_4=0\).

Write the three proper head clocks \(h_i=1-d_i\), reciprocal
clocks \(r_i=1/d_i\), and let \(e_j\) be the elementary symmetric
functions of the \(d_i\). The first four reverse nodes are the
terminal 1 and these heads. Their monic product is
\[
P_H=Y\prod_i(Y-d_i)=Y^4-e_1Y^3+e_2Y^2-e_3Y.
\]
The unique scalar interpolatory weights for the eleven nodes pay
degree eleven precisely when \(I(XBP_H)=0\), or \(e_2M_2=e_3M_1\).
Thus if \(M_2\ne0\), the exact restriction on the head coordinates is
\[
 r_1+r_2+r_3=L,\qquad L=M_1/M_2.
\]
One may specify two reciprocals arbitrarily over the field and get
the third, subject to distinct nonzero clocks and the actual paid
weights. If \(M_2=0\), scalar exactness forces \(M_1=0\), and the
cardinal formula below gives zero weights at all three proper
heads; this is not in the regular chart.

The scalar weights, obtained by integrating the actual cardinal
polynomials, satisfy
\[
 w_1=\frac{M_0-LM_1+M_2\sum_{i<j}r_ir_j}{B(1)},\qquad
 w_{h_j}=\frac{M_2r_j^4}
 {h_j B(h_j)(r_j-r_k)(r_j-r_l)},\quad \{j,k,l\}=\{1,2,3\}.
\]
In fact the head cardinal numerator is
\((d_k+d_l)M_2-d_kd_lM_1=-M_2d_kd_lr_j\); its
denominator is \(-h_j B(h_j)d_j(d_k-d_j)(d_l-d_j)\).
The terminal cardinal formula follows by dividing \(XBP_H\) by
\(X-1\) before integration. No endpoint weight is presumed positive.

## A complete finite paid-head search for fixed body

Let \(S=\mathbb Z[1/12!]\), and require the six body clocks, three
head clocks and their actual scalar weights to belong to \(S\).
For a prime \(p>12\) set \(g=v_p(M_2)\ge0\) and
\(t_i=v_p(d_i)\ge0\). The head formula before changing to reciprocals
gives the exact valuation relation
\[
v_p(w_{h_j})=g+\sum_{i\ne j}t_i-2t_j-v_p(h_j)
 -\sum_{c\in C}v_p(h_j-c)-\sum_{i\ne j}v_p(h_j-h_i).
\]
At a largest \(t_j\) the final sum is at least
\(\sum_{i\ne j}t_i\), since \(h_j-h_i=d_i-d_j\).
Thus \(\max_i t_i\le\lfloor g/2\rfloor\). Each remaining nonnegative
head-to-pin or head-to-head valuation is at most
\(g+2\lfloor g/2\rfloor\le2g\). In particular no new prime can
divide a head, a head-to-body gap or a head-to-head gap if that
prime does not divide the reduced numerator of \(M_2\). This
uses integrality, not the stronger assumption of unit scalar weights.

For a primitive \(h=m/n\in S\), \(n>0\), take any seven of the
eight rational pins \(\{0,1\}\cup C\), and write the reduced pins
\(p_i/q_i\), \(q_i>0\). Consider the seven nonzero linear forms
\(F_i=q_i m-p_i n\). For each \(\ell\in\{2,3,5,7,11\}\), put
\(e_\ell=\max_{i\ne j}v_\ell(q_i p_j-q_j p_i)\).
At most one form has valuation greater than \(e_\ell\): the two
integer eliminations of \(F_i,F_j\) would otherwise imply
that both \((q_i p_j-q_j p_i)m\) and
\((q_i p_j-q_j p_i)n\) have valuation greater than \(e_\ell\),
contrary to \(\gcd(m,n)=1\). Hence at least two of the
seven forms divide, up to sign, the explicit integer
\[
 \prod_{\ell\in\{2,3,5,7,11\}}\ell^{e_\ell}
 \cdot \operatorname{strip}_{S}(\operatorname{num}(M_2))^2,
\]
where stripping removes all factors \(2,3,5,7,11\) from the
absolute reduced numerator. Two chosen forms are an invertible
linear system for \(m,n\). Enumerating pairs of pins and pairs of
signed divisors therefore gives a complete finite list of possible
individual heads, not a height-limited search. Further screen
by the tighter bound on \(1-h\), the exact reciprocal sum, and
all scalar weights.

## Removing all head variables from the mixed top cut

Let \(\mathbf x\) list the nonzero scalar clocks in reverse order,
\(\mathbf y=\mathbf1-\mathbf x\),
\(\mathbf W_j=\mathbf w\odot\mathbf y^j\), and
\(\mathbf G=\mathbf W_3/6+\boldsymbol\Delta\), extending the
offset by zero at the heads and terminal. The baseline reverse
matrix \(K_0\) has three leading trapezoids, then body diagonal
\(y_i/4\); each of the later rows otherwise uses only the first
four power donors. It has the marked actions
\[
 K_0\mathbf W_0=\mathbf W_1,\quad
 K_0\mathbf W_1=\mathbf W_2/2,\quad
 K_0\mathbf W_2=\mathbf W_3/3+\mathbf G,\quad
 K_0\mathbf W_3=\mathbf W_4/4+(3/2)\mathbf y\odot\mathbf G .
\]
Because \(P_H\) vanishes on those first donors,
the baseline action on \(\mathbf W_4\) is the marked action on
the lower-degree remainder \(Y^4-P_H\), plus the true diagonal
action on \(\mathbf w\odot P_H(\mathbf x)\). If \(f\) belongs to
the actual degree-six old residual space, its weighted pairing
with \(\mathbf G\) and \(\mathbf y\odot\mathbf G\) is zero by
the scalar and offset moments, since \(f(0)=0\). Thus the
baseline fourth-power defect, tested against \(f\), is
\[
 Q_4(f)=I(f J_Y P_H)-I(fY P_H)/4 ,
\]
where \(J_Y\) integrates from \(Y=0\) to \(Y=1-X\), viewing its
argument as a polynomial in \(Y\). The second normalized
defect is
\[
 Q_U(f)= -\langle f(\mathbf x), K_0(\mathbf x\odot\mathbf G)\rangle
              +Q_4(f)/6=-I(fY^5)/120.
\]
To see the latter equality, rewrite its raw test vector as
\(\mathbf W_5/30-K_0\mathbf W_3/6-K_0(\mathbf x\odot\boldsymbol\Delta)\).
The final action here is the literal body diagonal \(Y/4\).
The offset read on \(fXY\) has degree at most 8 and no constant
term. All displayed scalar integrals have degree at most 11.

Label the first two *unmerged* body nodes in reverse order \(a,b\)
and the following two \(c,d\), followed by old copies \(u,z\).
Assume the first four power donors are regular, and the offsets
at \(a,b\) are nonzero. The first body row has no allowable marked
variation. The second row has one direction: vary the two body
entries, preserve the \(\boldsymbol\Delta\) read, compensate on
the first four power donors, and normalize the
\(\mathbf x\odot\boldsymbol\Delta\) read to one. Its fourth-power
read is
\[
 \beta=\frac{\Xi_b/\Delta_b-\Xi_a/\Delta_a}{b-a},\qquad
 \Xi_v=w_vP_H(v).
\]
If \(f\) vanishes at \(c,d\), the later two body coefficients
cannot help the top pairing with this \(f\). The two copy clocks
also give zero since the old residuals vanish at \(u,z\). Hence
\(Q_4(f)-\beta Q_U(f)=0\) is necessary in the regular chart.
Full sufficiency additionally requires the two evaluation ranks,
actual later directions and paid coefficients; these are not
deduced from this one cut.

For a degree-at-most-four test polynomial \(P_*\), interpret
\(\beta(P_*)\) by replacing \(\Xi_v/\Delta_v\) by
\[
 -6\,\frac{I(XP_* B/(X-v))}{I(XY^3 B/(X-v))}.
\]
For \(P_*=P_H\) this is the actual cardinal ratio, with the
head gaps and the body weight cancelled, not a formal scalar
proxy. Let \(P=\prod_{v\in\{c,d,u,z\}}(X-v)\), put
\(\nu_j=I(X^{j+1}Y^3P)\),
\(H=\nu_0\nu_2-\nu_1^2\), and
\(\mu_j(P_*)=I(X^{j+1}P_*P)\).
The two offset equations give
\[
 a+b=(\nu_0\nu_3-\nu_1\nu_2)/H,\qquad
 ab=(\nu_1\nu_3-\nu_2^2)/H.
\]
The two cardinal ratio denominators have product
\((\nu_1-a\nu_0)(\nu_1-b\nu_0)=-H\). Taking the difference
shows that
\[
 \beta(P_*)=6(\mu_0(P_*)\nu_1-\mu_1(P_*)\nu_0)/H.
\]
This slope depends only on the *later four* body clocks. In
particular \(\beta(Y^3)=0\), \(\beta(Y^4)=6\); for the latter
use \(Y=(1-v)-(X-v)\) and \(I(XY^3B)=0\) before taking the
difference of cardinal ratios.

Define the linear functional of \(P_*\)
\[
 {\cal T}_f(P_*)=I(fJ_Y P_*)-I(fY P_*)/4+\beta(P_*)I(fY^5)/120.
\]
It is zero on \(Y^3,Y^4\), including the fourth-power read
cancellation \(1/5-1/4+6/120=0\). Hence
\({\cal T}_f(P_H)=e_3{\cal T}_f(LY^2-Y)\). The nondegenerate
mixed cut is **independent of all three actual head locations**
after scalar exactness. This does not remove the whole-ideal
checks for actual row taps.

## A degree-seven last-body-clock fiber

For a fixed old bank and fixed \(z,u,c\), treat \(d\) as a
variable. Then \(P\) and all its moments are affine in \(d\).
Write \(N=\nu_0\nu_3-\nu_1\nu_2\), \(T=\nu_1\nu_3-\nu_2^2\)
and \(J_j=I(XY^jP(HX^2-NX+T))\), so \(J_j=H M_j\).
If the old residual space is cut out by
\(f(0)=f(z)=f(u)=0,\lambda(f)=0\), with literal mini-port tap
normal \(\lambda\), the candidate cut vector is
\[
 f=XP[\lambda(X^2P)-X\lambda(XP)].
\]
It has coefficient degree at most 2 in \(d\). If the bracket
vanishes identically at a candidate, the cut space is larger;
test both \(XP,X^2P\) instead. Otherwise it spans the cut
kernel. The scaled polynomial equality is
\[
 H\bigl(10 J_1 I(fY^3)-30 J_2 I(fY^2)\bigr)
 +\{J_1 H\beta(Y^2)-J_2 H\beta(Y)\}I(fY^5)=0 .
\]
Here \(J_j\) has degree at most three, \(H\) and
\(H\beta(Y^j)\) at most two. This is a degree-at-most-seven
polynomial in one body coordinate, after fixing the three named
clocks and the old bank. Once a rational root is found, split the
first two sites using the exact quadratic given above. A valid
candidate still needs the actual new \(\boldsymbol\Delta\), the
finite head stage, and both whole-row copies. In the canonical
stem these copies are literal: the old row at \(z\) is its
integrated six-port decoder (the future \(u\) tap vanishes by its
five-node primitive equality), and the old row at \(u\) is the
second integrated decoder. The forward cross block
\(EJ-TE\) therefore makes each raw suffix row a true copy plus
only earlier copy-coordinate shifts. There is no new paid stage
hidden in this application.

## Exact receipts and current limitations

- The 13-reduction census starts from all distinct reduced
  body supports of size at most six, explicitly allowing the
  body support to contain 1 or drop out at 0. It adds up to
  three new scalar labels, allowing collisions and zero masses.
  The only two combined anchored supports are the two in the
  positive-control packet. In particular at this prime every
  paid body has six distinct proper nonzero labels.
  \(M_2\) reduces to \(5,6\) in the two cases, and all 30
  Hankel guards are nonzero for any choice of the first two
  body sites. The accompanying core-only Lean module checks
  these exact values on **4.34.1, 4.35.0, 4.36.0,
  and 4.37.0-rc1**. The finite census, valuation proof and
  architectural reductions are separate from that Lean scope.
- Independent Fraction cardinals check the mass formulas and
  top cancellation on three exact rational body rules,
  two nonsymmetric completions each and all 90 pairs.
  The mixed polynomial also vanishes on the existing actual
  characteristic-thirteen width-18 control.
- The common-denominator scout takes any four anchors in
  \([-1,2]\) at a common \(S\)-denominator at most 120; the
  other two have no height bound. There are exactly three
  distinct surviving rational rules in this scout. All three
  have unpaid offsets. Independently and without a head
  height cutoff their finite signed-divisor searches have
  \(6,0,7\) individual head candidates and **no** reciprocal
  triple. This is only a statement about these three bodies.
  Exact old-parameter factoring through every one of their
  540 copy/cut choices also finds no regular rational stem.
- A separate pilot of the degree-seven fiber uses 14 old
  normalized parameters and 155 clocks, with three fixed
  body coordinates and the fourth solved exactly. It tries
  21,262 exact fibers under its printed regularity gates;
  2,925 survive its rational-root residue sieve and are
  factored. There is no new rational/body candidate. The
  regular finite-field pilot uses the known positive 13
  charts only as a search accelerator, not as an exhaustion
  of branches with dependent column directions modulo 13.

Replay the independent identities and finite arithmetic with
\(\mathtt{python3\ -B\ audit\mbox{-}cancellation.py}\),
\(\mathtt{python3\ -B\ finite\mbox{-}shapes.py\ 13\ 17\ 19\ 23\ 29}\)
and \(\mathtt{python3\ -B\ finite\mbox{-}paid\mbox{-}heads.py}\).
The optional bounded searches have exact inputs and printed
counts: \(\mathtt{g++\ -O3\ body\mbox{-}sweep.cpp\ -lgmpxx\ -lgmp\
-o\ body\mbox{-}sweep}\), then
\(\mathtt{./body\mbox{-}sweep\ 1\ 120\ 2}\);
\(\mathtt{python3\ -B\ full\mbox{-}regular13.py}\),
\(\mathtt{python3\ -B\ top\mbox{-}fiber.py\ 14}\), and
\(\mathtt{python3\ -B\ fixed\mbox{-}body\mbox{-}old.py}\).
Arbitrary-rational factorization is by SymPy; run from this
packet or a temporary copy of it. None of the two-copy work
changes the certified universal width 19, or the separate
localized and coefficient-domain-specific width-18 bounds.
