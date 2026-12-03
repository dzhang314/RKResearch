# One retained F11 evaluation clock: real chronological dispatch

Consider the literal nineteen-row
[five-evaluation dense-six F11 attachment](../erk12-f11-five-eval-distinct-live-order12-veto)
at any nonzero real dilation of any of its four heads. There are
eight distinct raw clocks, all with nonzero raw ordinary weights.
Exactly one raw clock \(r\) equals an old evaluation site; the other
seven avoid all five such sites. The raw row at \(r\) is retained,
not assumed to be a duplicate. The two old actuation columns and
the raw strict block are arbitrary.

The theorem is a **necessary chart reduction, not a global stage
bound or an existence claim**. Order twelve would force:

1. The retained clock \(r\) is one of the two old nonliteral primitive
   sites \(a,b\), and is not the physical terminal. That terminal is off
   all old evaluation sites and has clock 1.
2. The first actual deviation \(\delta_0=\lambda B-\lambda T\)
   vanishes everywhere. The next deviation
   \(\delta_1=\lambda TB-\lambda T^2/2\) is nonzero off the retained site.
   Here \(T=1-X\) on the raw clocks, and \(\lambda\) is the raw output.
This still leaves a special movable scalar-mesh branch at the
permitted scales, as well as repeats and other weights or
attachments outside this theorem.

## 1. Actual tests and seven-site interpolation

Write \(K_5\) for the nodal polynomial of \(0,a,b,x,y\),
\(\ell_s=K_5/((X-s)K_5'(s))\) for its cardinal at \(s=a,b\),
\(N=N_7\) for the monic polynomial of the seven off-site raw
clocks, and \(N_8=(X-r)N\) for all eight raw clocks. The old
row at \(s\) has ordinary weight \(b_s\); write \(\lambda_r\)
for the physical retained raw weight, and \(W_r=b_r+\lambda_r\)
for the **pooled scalar** weight at \(r\). Pooling here is only
for scalar quadrature. It identifies neither physical row.
At all other old sites their scalar weights remain \(b_s\).

The original ranks and order tests from the distinct-live
packet use no assumption that a raw clock avoids the old sites.
They force the old ordinary support to be the five evaluation
rows and give the degree-eleven scalar rule on the twelve
distinct potential sites. Those positions have their cardinal
scalar weights, including any zero pooled weight. For each bad
primitive site \(s=a,b\) the exact pure actuator moments are
\(\lambda C^m U_s=b_s s^m\) for \(0\le m\le5\), with
\(C\) multiplication by the primal clock. For costs \(k=1,2,3\),
the eligible covector tests (used below on specific covectors) are
\[
 v E(K_5P_{6-k})=0,\qquad
 v(s^m E\ell_s+C^mU_s)=0 \quad(0\le m\le5-k).
 \tag{1}
\]
Indeed the true safe size-seven source rank is two in
\(K_5P_1\); successive bushes give every next safe degree.
With one size-six child and \(m\) leaves the two true bad
primitive responses have full rank, and separate exactly the
displayed correction vectors. All these source inputs have
size at most \(12-k\).

For any \(v\) satisfying (1), put \(j=k-1\). The scalar tests
on the seven off-site raw nodes give
\[
          v_i=\frac{p(c_i)}{K_5(c_i)N'(c_i)},\qquad p\in P_j
                        \quad(c_i\ne r).                 \tag{2}
\]
No formula for \(v_r\) has been assumed. All \(K_5(c_i)\)
in (2) are nonzero by the stipulated avoidance. The scalar
cardinal rule gives
\[
     G(c_i)=\lambda_i K_5(c_i)N'(c_i)
          =\int_0^1 K_5(X)N(X)/(X-c_i)\,dX
                    \quad(c_i\ne r).                    \tag{3}
\]
For every \(Q\in P_6\), the polynomial
\[
   \mathcal B_Q(Y)=\int_0^1 K_5(X)
       [Q(Y)N(X)-Q(X)N(Y)]/(X-Y)\,dX                     \tag{4}
\]
has degree at most six and takes value \(G(c_i)Q(c_i)\).
If \(\deg Q\le d\), its coefficient in degree \(d\) is
\[
   [Y^d]\mathcal B_Q
       =\sum_{\ell=d+1}^7 [X^\ell]N\int_0^1 K_5Q X^{\ell-d-1}.
 \tag{5}
\]
This follows by expanding the divided monomials. Thus when
\(\deg\mathcal B_Q<d\), earlier zero moments up to \(5-d\)
restore the moment \(6-d\). We only use this with \(d\ge2\).

## 2. First deviation and transport at the retained site

Fix a bad site \(s\ne r\). The original six pure moments,
on all eight distinct live raw clocks, give
\[
    (c_i-s)\lambda_iN_8'(c_i)U_{i,s}=P_s(c_i),\quad
             P_s\in P_2,\quad P_s(s)=-b_sN_8(s).
\]
If \(P_s=0\) the entire column and \(b_s\) vanish, including
at \(r\ne s\). Then the zero mark in (1) gives \(p(s)=0\).

Suppose \(p,P_s\ne0\), and \(j=0\) or 1. Let \(Q_s\) interpolate
\(pP_s/G\) on the seven off-site nodes. It is nonzero since
\(0\ne pP_s\in P_{2+j}\). Subtracting consecutive marks
gives the original difference measure with masses
\(m_i=(c_i-s)v_iU_{i,s}\), whose moments through degree \(3-j\)
vanish. On off-site nodes,
\(m_i=Q_s(c_i)/((c_i-r)N'(c_i))\).
Multiplying test polynomials by \(X-r\) kills the \(r\) entry,
so leading interpolation gives \(\deg Q_s\le3+j\)
and \(\int K_5Q_s P_{2-j}=0\) by (3).
The original constant difference **retains** the transport
\[
                 (r-s)v_rU_{r,s}=Q_s(r)/N(r).             \tag{6}
\]
Subtract \(1/(r-s)\) from \(1/(X-s)\) in the difference
read. Then \(vU_s=-Q_s(s)/N_8(s)\) by cardinal interpolation;
the zero mark gives \(Q_s(s)=-(s-r)p(s)/K_5'(s)\).
By the scalar rule and the displayed value of \(P_s(s)\),
\[
 \int\ell_s Q_s=b_s Q_s(s)
                   -p(s)P_s(s)/(K_5'(s)N(s))=0 .
\]
Here the off-site cardinal summation has denominator \(N\);
there is no contribution at \(r\) because \(\ell_s(r)=0\).
Equations (4), (5) with \(d=3+j\) restore the missing
moment \(3-j\), since \(\mathcal B_{Q_s}=pP_s\).
Hence \(Q_s\perp (K_5/(X-s))P_{4-j}\).
Nothing required division by \(v_r\) or its actuator.

Under order twelve the original first deviation satisfies (1)
at \(k=1\). If its \(p\) in (2) were nonzero, it would be a
nonzero constant. There is a bad site \(s\ne r\); \(P_s=0\)
would give \(p(s)=0\), so \(Q_s\) is nonzero. The last
orthogonality forces both previously proved first scale
determinants at \(s\) to vanish, impossible by their exact
nonzero resultant. Thus \(\delta_0\) is supported only
on the actual retained raw coordinate, whether or not its
entry there is zero.

## 3. Literal selector, original unary inputs and dispatch

Call the retained actuator entries the **literal selector**
if \(U_{r,s}=-\mathbf1_{r=s}\) for \(s=a,b\), where the
subscripts denote physical row and actuator column. If any
covector in (1) is nonzero but supported only at \(r\),
its \(m=0\) paired tests force exactly this selector.
Then in (1) the entire \(r\) contribution drops, and the
six pure moments on just the seven off-site nodes represent
\(W_s s^m\), with \(W_s=b_s+\lambda_r\mathbf1_{r=s}\).
On those nodes
\[
 (c_i-s)\lambda_i N'(c_i)U_{i,s}=P_s^\flat(c_i),\quad
                    P_s^\flat\in P_1,\quad
 P_s^\flat(s)=-W_s N(s).
\]
On an eligible \(v\) at \(k=2,3\) with \(p\ne0\), the same
difference tests, now without a factor \(X-r\), give a
nonzero \(Q_s\) from \(pP_s^\flat/G\) for each
\(P_s^\flat\ne0\). It has degree at most \(2+j\) and
\(\int K_5Q_sP_{3-j}=0\);
\(Q_s(s)=-p(s)/K_5'(s)\) and \(\int\ell_s Q_s=0\) by
the pooled mass \(W_s\). Equations (4), (5) add moment
\(4-j\), since \(pP_s^\flat\) has degree at most \(1+j\).
Thus \(Q_s\perp (K_5/(X-s))P_{5-j}\).
If \(P_s^\flat=0\) one instead has \(W_s=0\) and
\(p(s)=0\), by the zero mark. At \(k=2\) the affine \(p\)
cannot vanish at both bad sites, and the first scale
resultants therefore force \(p=0\).

At \(k=3\), additionally suppose an off-site terminal clock \(1\)
and \(v\) zero there. Then \(p(1)=0\), and the quadratic \(p\)
again cannot vanish at both bad sites. Now \(Q_s(1)=0\);
writing \(Q_s=(X-1)Q_*\) forces the marked determinant at \(s\).
If \(P_t^\flat=0\) at the other site, recover its determinant
as follows. Interpolate \(H\in P_6\) on the seven off-site
nodes with values
\(\lambda_i(K_5/(X-t))(c_i)N'(c_i)Q_s(c_i)\).
The exact identity
\((X-t)H-[X^6]H N=pP_s^\flat\)
evaluated at \(t\) forces \([X^6]H=0\) by \(p(t)=0\).
This coefficient is \(\int (K_5/(X-t))Q_s\), using
the actual \(W_t=0\) and all other old factors. The
known \(K_5P_2\) orthogonality gives the missing marked
determinant. The two marked determinants are noncommon,
so \(p=0\) also in this case.

Here is the original unary argument needed to transport a
selector. For any original tree \(\tau\), let \(h_\tau\)
be its nominal derivative polynomial minus its old
decoded profile, and \(f_\tau=Eh_\tau+e_\tau\) where \(e_\tau\)
is its actual raw derivative deviation. For every unary
extension of a child of size at least seven,
\[
 f_{[\tau]}=Bf_\tau+F(h_{[\tau]}-Ih_\tau),\qquad
 F(h)=Eh+\sum_{s=a,b}U_s h(s).
\]
The identity is obtained by applying the physical attachment
to the child; at the old bad site \(s\) the bracket's value
is exactly \(R_s(\Phi_{\tau,F})\). With the selector,
\(F(h_{[\tau]}-Ih_\tau)(r)=0\): it is zero at the truthful
contacts and explicitly canceled at a bad site.
For \(j=0,1\), the true \(\delta_j\) annihilates every
\(f_\tau\) with \(7\le|\tau|\le11-j\), not just eligible
ones. This follows by subtracting the shifted output of the
child from the original marked unary output: apply the
degree-eleven scalar rule to \(T^j(h_{[\tau]}-Ih_\tau)\),
use the pure actuator moments on the two nonzero old
bracket values, and use
\(\int T^j I h_\tau=\int T^{j+1} h_\tau/(j+1)\).
The corresponding marked output equality for \(\tau\)
is a linear combination of actual leaf-addition order
conditions, since old output is at literal evaluation
sites. Thus if \(\delta_0\), respectively \(\delta_1\), is
nonzero and supported on \(r\), the actual row \(B_{r,:}\)
satisfies (1) at costs two, respectively three, by testing
\(\delta_j f_{[\tau]}\) on the just-described original
eligible \(\tau\).

If the physical terminal is at \(r\ne1\), its strict last
column and live weight imply \(\delta_0(r)=-\lambda_r(1-r)\ne0\).
The selector and its cost-two row test now force every
off-site entry of \(B_{r,:}\) to vanish; its \(r\) entry is
already zero by strictness. Consequently the actual incoming
row at \(r\) is \(I_rD+U_{r,r}R_r\) if \(r\) is bad, and
\(I_rD\) otherwise. This equals the earlier literal old row.
Identical padded incoming rows can be merged: add their
ordinary weights and transfer every later read of the deleted
row to the earlier identical row. Strictness and every
elementary weight persist, contradicting the real eighteen-stage
floor.

If the physical terminal is off-site it has clock 1 by
\(\delta_0=0\) there. In this case \(\delta_1\) cannot be
supported only on \(r\): the live penultimate clock differs
from 1, so that deviation is nonzero there. If supported only
on \(r\), this makes \(r\) penultimate and gives the selector.
Its row \(B_{r,:}\) passes the cost-three test above, and is
zero at the terminal and its own coordinate, so it must vanish.
But at the preceding live donor \(i\ne r\), the zero off-site
\(\delta_1\) would give
\(\lambda_r(1-r)B_{r,i}=\lambda_i(1-c_i)^2/2\ne0\):
a contradiction. In particular \(\delta_0(r)\) cannot be
nonzero, since that would give the selector followed by the
cost-two proof forcing \(\delta_1\) supported on \(r\).
Therefore \(\delta_0=0\) globally in this case.
If \(r\) is truthful, the nonzero affine \(p\) for \(\delta_1\)
has \(p(1)=0\) so no \(P_a,P_b\) is zero. Both \(Q_s\) in
section 2 vanish at the off-site terminal 1 and force both
noncommon marked determinants. Thus \(r\) must be bad.

It remains to exclude physical terminal \(r=1\). In this
case \(\delta_1(r)=0\) and its off-site affine \(p\) is
nonzero by the penultimate donor. If \(r\) is truthful, both
bad sites use section 2, and (6) gives \(Q_s(1)=0\).
At least one \(P_s\ne0\); an inactive other \(P_t\) gives
\(b_t=p(t)=0\). The preceding degree-six interpolation of
\(H\), now with \(P_s\) in place of \(P_s^\flat\), again
recovers the missing marked determinant. Thus the two
noncommon marked determinants close this case.

## 4. Terminal-bad exception and fixed scale

Suppose \(r\) is bad. At its own actuator, the pure moments
on the seven off-site nodes have target
\((b_r-\lambda_r U_{r,r})r^m\), so their relation uses a linear
\(P_r^\flat\) and denominator \((X-r)\lambda_i N'(c_i)\).
The consecutive paired differences have **no** retained term
since \(c_i-s=0\) there when \(s=r\), even without a selector.
For \(j=1\) and nonzero \(p\), if \(P_r^\flat\ne0\), its
corresponding \(Q_r\) has degree at most three, with
\(\int K_5 Q_r P_2=0\) by the difference tests, and via (4),
(5), \(\int K_5Q_rP_3=0\). Consequently
\(D_K=\det(\int K_5 X^{i+j})_{0\le i,j\le3}=0\).
The exact replay verifies, on all four scaled heads
and either choice of bad \(r\), that:
* at the scale making \(r=1\), both \(D_K\) and
  \(D_t^\#=\det(\int (X-1)(K_5/(X-t))X^{i+j})_{0\le i,j\le3}\)
  are nonzero, where \(t\) is the other bad site.

For a physically terminal \(r=1\), (6) gives \(Q_t(1)=0\);
the nonzero \(D_t^\#\) then forces \(P_t=0\) and \(p(t)=0\).
The nonzero \(D_K\) forces \(P_r^\flat=0\), so that the
actual \(r\)-column of the actuator vanishes off-site. Since
\(\delta_1(r)=0\), the own zero mark forces \(p(r)=0\).
The two distinct roots contradict nonzero affine \(p\).

This proves the stated dispatch: the single possible contact is bad
and nonterminal, the actual terminal is an off-site 1,
and the two deviations have the stated supports. The surviving
bad-contact actuator ratios are analyzed separately.

## Replay

Requires Python 3, SymPy and python-flint. Set RK_RESEARCH_DIR
to the research directory when out of tree.
The replay pins the prerequisite and its exact real head branches,
checks independent Bezout and unpooled transport identities,
and proves the eight paired fixed-scale signs by outward interval
arithmetic. Previously proved first/marked resultants remain the
prerequisite; no new order-twelve tableau is asserted.

    sha256sum -c MANIFEST.sha256
    python3 -B verify.py | cmp - verify.log
