# Two independent fifth inputs cannot use ten distinct off-contact scalar rows

Use the [rational nine-row dense-five bank](../erk12-f9-two-independent-sixth-means)
with any common nonzero real dilation. Denote its three
distinct physical contacts by \(0,a,b\); its degree-four decoder
\(D\) evaluates and integrates there by the actual old stage
evaluation and integration rows. The old ordinary weights
are supported on those contacts. This theorem concerns ten
additional, distinct physical scalar clocks \(x_i\) all off the
three contacts, with each attached ordinary weight
\(\lambda_i\ne0\). Signs and exterior clocks are unrestricted.

The original appended block \(B\) is strictly lower
triangular in its actual chronology. The incoming old block is
\[
                (I_X-BE_X)D+U\chi .                    \tag{1}
\]
Here \(E_X,I_X\) evaluate and integrate to the ten listed
clocks, \(\chi\) is a pair of old covectors vanishing on
every actual rooted profile through size four and having
rank two on the original size-five profiles, and the
ten-by-two matrix \(U\) has rank two.
**No tableau in this chart has order twelve.**
This is not an unrestricted 19-stage theorem.

## 1. The required conditions on the actual two fifth inputs

Set \(K(X)\coloneqq X(X-a)(X-b)\) and
\(N(X)\coloneqq\prod_i(X-x_i)\). The original bush
tree conditions through size twelve give the signed
scalar moment rule through degree eleven. In particular,
since \(K\) is zero on all three old weight sites,
\[
           \int_0^1 Kf=\sum_i\lambda_i K(x_i) f(x_i)
                                   \qquad(\deg f\le8). \tag{2}
\]
Each raw profile through size five is nominal: all its
children have size at most four, so (1) has zero added
action on them and its compensator cancels chronologically.
A source child of size five has actual scalar incoming
primitive equal to its nominal one plus \(U\chi(\Phi_{u,F})\).
At the old contacts that primitive is nominal by the
literal contact rows. A root with one such child and
\(j\) leaves therefore gives, from each actual size-five
direction and the scalar moments,
\[
      \sum_i\lambda_i x_i^j q_i=0
                \quad(0\le j\le6,\ q\in\operatorname{im}U).
                                                            \tag{3}
\]
Using two size-five children with zero or one added leaf
gives the bilinear and marked bilinear tests
\[
 \sum_i\lambda_i x_i^j q_i q'_i=0
         \quad(j=0,1,\ q,q'\in\operatorname{im}U).          \tag{4}
\]
The two terms linear in the defect are paid by (3) with
the fifth primitive's nominal degree five plus the
possible leaf; the two original roots have sizes
eleven and twelve. Neither (3) nor (4) needs one of the
fifth directions to have zero nominal coefficient.

By leading interpolation, (3) says the rank-two image
of \(U\) corresponds to a polynomial plane \(H\subset P_2\):
\[
         q_{p,i}=\frac{p(x_i)}{\lambda_i N'(x_i)}
                 \qquad(p\in H).                         \tag{5}
\]
Consequently (4) says the ten masses
\(\omega_i=1/(\lambda_iN'(x_i)^2)\) kill \(H\cdot H\)
and \(XH\cdot H\).

If \(H\) has relatively prime basis \(p,q\) with one,
say \(q\), of degree two, the six polynomials
\(p^2,pq,q^2,Xp^2,Xpq,Xq^2\) span \(P_5\).
Indeed a relation \(A p^2+Bpq+Cq^2=0\) with
\(A,B,C\in P_1\) first gives \(q\mid A\),
then \(q\mid B\), so \(A=B=C=0\).
The square tests then give \(\omega_i=F(x_i)/N'(x_i)\)
with a nonzero \(F\in P_3\), again by leading interpolation.
Thus \(\lambda_i N'(x_i)F(x_i)=1\).
Apply (2) with \(f=F(KF/X)\). It has degree at most
eight; the discrete right side is the leading read
of \(K(KF/X)\), degree at most eight, and is zero.
Its continuous value \(\int_0^1 X(KF/X)^2\) is strictly
positive. This rejects the coprime degree-two case.

The other two possibilities are \(H=P_1\) or
\(H=(X-\alpha)P_1\) for some real \(\alpha\).
Writing \(H=\ell P_1\), respectively \(\ell=1\) or
\(\ell=X-\alpha\), the square tests and interpolation
now give a nonzero \(F\in P_5\) with
\[
            \lambda_i N'(x_i)F(x_i)=\ell(x_i)^2
                              \quad\text{at every }x_i.   \tag{6}
\]
There is no division at a zero of \(\ell\).

**At least two of \(F(0),F(a),F(b)\) are nonzero.**
Indeed suppose \(g=\gcd(K,F)\) has degree \(m\ge2\);
put \(F_0=F/g\). The polynomial \(f=F_0(KF_0/X)\)
has degree at most \(12-2m\le8\).
Apply (2) to this \(f\). Cancellation of \(g\) is
legal at all ten off-contact nodes. By (6) the right
side is the leading read of \((K/g)\ell^2(KF_0/X)\),
whose degree is at most \(12-2m\le8\), so it vanishes.
The left side \(\int_0^1X(KF_0/X)^2\) is strictly positive.
This argument makes no sign assumption on \(K\) itself.

## 2. The original unmarked primitive forces the contradiction

For an original rooted input \(u\), let
\(h_u\coloneqq g_u-D\Phi_{u,F}\), where \(g_u\) is
the nominal derivative monomial. If all children of \(u\)
have sizes at most four, the actual raw vector is nominal
and \(K\mid h_u\). Call these roots safe here.
Two independently evaluated actual catalogues in the replay
give the cumulative safe source ranks
\(2,4,5,6,7,8\) through sizes \(6,\ldots,11\).
The rank eight and the degree and contact bounds give the
whole \(K P_7\) through size eleven.

At the original unary root above such a safe input, the
scalar incoming error is \(BE_Xh_u-E_XJh_u+
U\chi(\Phi_{u,F})\). The old contacts have error
\(-Jh_u\) there; the last term on the scalar rows has
zero ordinary output by (3). The true scalar rule
integrates \(Jh_u\) through degree eleven. Therefore
\[
 (\lambda^{\mathsf T}B)E_X h=\int_0^1 Jh
       =\int_0^1(1-X)h \qquad(h\in KP_7).
\]
Applying (2) to the last integral, its true deviation
has the leading-interpolation form
\[
 \delta_i\coloneqq(\lambda^{\mathsf T}B)_i-\lambda_i(1-x_i)
             =\frac{d(x_i)}{K(x_i)N'(x_i)}
             \quad(d\in P_1).                            \tag{7}
\]

There are additional **original** primitive inputs.
Take a unary parent of a genuine size-five input,
and attach \(j\) leaves at that parent's root, \(0\le j\le5\).
This gives an input of size \(6+j\), having raw error
\(x_i^j q_i\) for its actual \(q=U\chi(\Phi_{t,F})\).
This input's \(h\) is in \(K P_{2+j}\), since its old
contacts are still truthful on size-five primitives,
and its degree is at most \(5+j\). Repeat the preceding
unary test on this input; its size is at most twelve.
The same nominal and direct terms cancel, and the
\(K P_7\) payment removes its \(h\). Thus
\((\lambda^{\mathsf T}B)\operatorname{diag}(X)^j q=0\).
The other part of (7) kills the same vector by (3), so
\(\delta\operatorname{diag}(X)^j q=0\) for all such \(j,q\).

For the available direction \(p=\ell\in H\), (5) and
(6) give \(\ell(x_i)q_{\ell,i}=F(x_i)\) at every node,
including a possible \(x_i=\alpha\).
It follows that \(\sum_i\delta_i F(x_i) f(x_i)=0\)
for every \(f\in P_2\), with degree cost at most three.
For any contact \(a_0\), take \(f=K/(X-a_0)\).
Dividing \(dF\) by \(X-a_0\), the polynomial quotient
has degree at most five and contributes zero to its
leading cardinal sum. The remaining term is
\(-d(a_0)F(a_0)/N(a_0)\), by the cardinal identity
for the constant polynomial at \(a_0\). Thus
\(d(a_0)F(a_0)=0\) at each contact.
At least two values of \(F\) are nonzero, so \(d=0\).

The last literal raw column of \(B\) is zero. In (7)
it now gives \(\lambda_{\rm last}(1-x_{\rm last})=0\).
Its actual mass is live, but \(x_{\rm last}\ne1\) is not
automatic for arbitrary dilation. The same argument
with **one original outer leaf mark** covers this last
boundary:

* The marked deviation is
  \[
     \delta_i^{(1)}
     \coloneqq(\lambda^{\mathsf T}(1-C)B)_i
                         -\lambda_i(1-x_i)^2/2
          = d_1(x_i)/(K(x_i)N'(x_i)),\qquad d_1\in P_2 .
  \]
  Here the costs leave the actual safe \(K P_6\).
  The marked tests on the preceding genuine inputs
  leave \(0\le j\le4\). Thus again \(d_1(a_0)F(a_0)=0\).
* If \(1\) is a contact, it is excluded from the raw
  mesh and the unmarked contradiction already applies.
  If it is off the contacts and is the actual last
  raw clock, the last marked deviation is zero as
  well. Hence \(d_1(1)=0\). Its at least two other roots
  are distinct from that raw clock, so \(d_1=0\).
  The penultimate column then has marked read zero
  because its only possible receiver has \(1-x=0\).
  Its canonical marked read is nonzero since its
  distinct clock is not 1 and its mass is live.

This finishes the exact contradiction for any nonzero
dilation and any placement of a possible off-contact
literal clock 1. Repeat labels, retained contact labels,
zero raw weights, and a rank-one fifth image are not
covered.

## Replay

The old literal is content-pinned. Run using standard Python 3,
with RK_RESEARCH_DIR set to the canonical research directory
for an out-of-tree replay:

    sha256sum -c MANIFEST.sha256
    python3 -B verify.py | cmp - verify.log

Only the source-rank facts require the finite arithmetic.
The signed quadrature, polynomial and causal arguments above
are characteristic-zero real proofs, not a Lean certificate
or a numerical fit.
