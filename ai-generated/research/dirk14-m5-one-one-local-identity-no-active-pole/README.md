# Real DIRK14 width 19, \(M_5\), one reverse and one forward axis: no local terminal identity without an active pole

**Scope.** Real ordinary width 19, order 14, \(C(2)\), actual
terminal-one with zero terminal column and literal first zero
row, in the full-\(E_{11}\) \(M_5\) double-gain chart
\((e_7,\ldots,e_{11})=(14,15,17,18,19)\), with the true
[common scalar, forward and reflected strips](../dirk14-m5-reverse-core-zero-pools/README.md).
Take \(k=\dim U_r=1,\ z_{\rm core}=\dim U_f=1\) and an
actual local nonzero cubic \(h=\mu H\in U_f\).
This excludes the **polynomial terminal identity** in the
constant fourth and affine inactive-pole charts, even when
\(bw\) genuinely escapes \(U_r\). A simple active pole is
handled separately. No unrestricted stage bound is claimed.

## 1. True normalization and low clean divisor

The [local fourth argument](../dirk14-m5-one-forward-local-fourth-reduction/README.md)
applies to \(k=1,2\), independently of the rank-five saturation.
It forces \(f_4=2\) and supplies a true grade-four
\(v=wL(c)\) from \(Ah\) after its mask component is removed,
\(0\ne L\in\mathcal P_1\); \(H\) is the actual one-clock
indicator at the first nonzero clock \(\tau\).
The local span of \(H,w\) at \(\tau\) is independent if
both are present, by the clock-local orthogonal choice of \(w\).
Normalize \(L=1\) or \(L=x-\theta\).
Physical overlap would require \(L(\tau)=0\) and an active
head there; thus in the cases in scope \(Hw=0\).
From \(v^2\in F_8\) and its zero terminal/mask values,
\[
       v^2=wP(c),\quad \deg P\le5,\quad
       e_s=G(c)+u_s+wS(c),\quad \deg S\le4,\quad G=xD .
\]
Indeed the sole clean scalar \(H_8=L_6+L_7\) leak of \(F_8\)
is killed by its nonzero endpoint value, and the \(H\)
coefficient is zero on the actual mask. On each active
head away from a zero of \(L\), \(w=P/L^2,\ v=P/L\)
are its unique nonzero amplitudes. The terminal remainder is
\(\Delta=L^2G+SP\), which vanishes on all head labels.
At an active pole this vanishing follows from the square
without division; it is not needed yet.

In the present packet \(\Delta=0\).
For \(L=1\), \(P\mid G\) with \(3\le\deg P\le5\).
Degree at most four gives the true pure-clean grade-four
contrast \(P(c)-w-P(\tau)H\), with at most \(8-\deg P\)
support labels, excluded by the
[cheap clean-class gate](../dirk14-m5-clean-class-zero-forward-core/README.md).
For affine \(L\), the top degree gives \(\deg P=5,\ \deg S=4\).
If \(L\mid P\) and the pole is inactive, division of the scalar
identity shows \(P/L\) has at least three fixed distinct
\(G\)-roots: it is a quartic divisor of \(G\) when \(L\) divides
\(P\) simply, or is \(L\) times a cubic divisor otherwise.
The genuine grade-four \( (P/L)(c)-v-(P/L)(\tau)H\)
is clean-only because no pole head is active. Its support
size is at most five, so the same gate excludes it.
Thus we need just \(L=1\) with quintic \(P\), or affine \(L\)
with \(P(\theta)\ne0\) (inactive by the actual square).
In both cases \(P\mid G,\ \deg P=5\).

The literal grade-five clean-only vector
\(\Theta=P(c)-L(c)v-P(\tau)H\) has model \(P\).
It obeys the hypotheses of the
[fixed quintic divisor chronology](../dirk14-m5-disjoint-identity-quintic/README.md),
§2: the actual grade-five/six inputs and pure \(F_7\) hold
unchanged, not any prescribed signed weight. Hence \(P(0)\ne0\);
normalize \(P=D/[429(x-a)]\), with \(a\) the first physical
proper clean clock, \(i_a\) its first clean stage, and
\[
                   A_{i_ai_a}=J[xP](a)/(aP(a))\ne0 .
\]
The true support of \(\Theta\) is the clean class at \(0,a,1\).
The actual clean ordinary masses there equal their positive
standard Lobatto masses \(\beta_r^0\): pair \(\Theta c^j\)
against \(b\), \(j=0,1,2\), and compare the exact Lobatto
rule, which has no other nonzero \(P\) values. The three
site Vandermonde, with nonzero \(P\) values, proves all three
clean class masses, including existence. Pairing the same
inputs against \(q\in M_5\) instead shows that these three
literal clean signed class sums are zero.

## 2. Actual clock trace and exact signed/ordinary compensation

Here the true reverse bands are
\[
 M_3\subset U_r+\mathbb R q,\quad
 M_4\subset U_r+q\mathcal P_1,\quad
 M_5=U_r+q\mathcal P_2,\quad M_6=U_r+q\mathcal P_3,\quad
 M_7^0=U_r+q\mathcal P_4 .
\]
The actual \(bH\in M_3\) is supported at one clock.
The head \(q\) is blockwise orthogonal to \(U_r\) and has
at least six raw supported labels, so the \(q\)-coefficient
of \(bH\) is zero (compare at a different supported label).
Thus \(bH\in U_r\), and \(q(H)=0\) by its true grade.
The mask is ordinary and signed silent.

The invariant numerical \(B_\infty=\operatorname{Ann}U_r\)
has dimension 18 and exact local trace \((1,H,w)\).
In this no-active-pole geometry the possible mask, head,
and literal clean classes at each clock are separated by
that trace: the mask is disjoint from the nonzero single
amplitude of each head; all clean clocks are fixed Lobatto
knots by the literal terminal. At the root of an affine
\(L\), the only possible clean labels are among \(0,a,1\),
since \(P(\theta)\ne0\), and no head is active. No extra classes besides the mask, heads, and literal
cleans exist: on every row either \(H\ne0\), \(w\ne0\),
or they both vanish. Distinct-clock local ranks sum exactly,
by the clock-invariance of \(B_\infty\).
Therefore with \(K\) the monic hull of the \(m\) heads and
\(P_T\) the monic hull of the \(t\) actually present clean
roots of \(P\), we have
\[
                            m+t=18-1-3=14.
\]
The mask and head may share a numerical clock without
merging their physical classes. \(K,P\) have no common root.

Let \(q'\) be the signed numerical pool obtained by scaling
each class \(q\)-mass by \(1/L(r)^2\) where nonzero.
Set it zero at a zero of \(L\): there is no active head
there, and any mask/clean class there already has zero
\(q\)-mass. The supported labels lie among the distinct
roots of \(P_T K\). A head at one of \(0,a,1\) is not
contaminated by its clean class because the latter is
signed silent. The true \(q\) scalar moments through ten
and \(qw\) moments through seven give
\[
              q'(L^2\mathcal P_{10})=q'(P\mathcal P_7)=0 .
\]
The second equality uses \(w=P/L^2\) on every head and
\(P=0\) on every potentially signed clean. The two
polynomial spaces sum to all \(\mathcal P_{12}\):
their dimensions are 11 and 8, and their intersection
is \(L^2P\mathcal P_5\) of dimension six, by coprimality
(and the same degree comparison for \(L=1\)).
The nonzero numerical \(q\)-pool premise is automatic
here: the [zero-pool support inequality](../dirk14-m5-reverse-core-zero-pools/README.md)
would give \(9\le8\) at \(k=z=1\).
Hence \(q'\ne0\), and its 14-label cap and moments through
12 give the sharp barycentric law
\[
                q'(r)=\kappa/(P_T K)'(r),\qquad \kappa\ne0 .
\]
In particular every head and every present \(P\)-root
clean has nonzero actual signed class mass \(W\).

Use the literal weighted \(b v\in M_4\),
\(bv=u+q A_1(c)\), \(\deg A_1\le1\).
The actual class tests at the \(P_T\)-roots force
\(A_1=P_T B_1\) (possibly zero) since \(v=0\) there
and their \(W\) is nonzero. At a head
\(\beta_{\rm h}/W_{\rm h}=L B_1/P_U\), \(P_U=P/P_T\).
The exact ordinary **numerical** deviation from the
fixed Lobatto rule on \(P K\) is the residue vector
\[
        \delta_r=\frac{\kappa L(r)^3 B_1(r)}{(P K)'(r)} .
\]
At heads this follows from the true \(bv\) expression
and the barycentric law; if a head shares \(0,a,1\)
the actual competing clean class mass is already
\(\beta_r^0\). The proposed residues have zero moments
through 13, since \(\deg(L^3 B_1)\le4-t\) and
\(\deg(PK)=m+5=19-t\). The same moments vanish for the
actual deviation by order 14. Their difference is supported
only on the five \(P\)-roots and is zero by Vandermonde.
This includes \(A_1=0\); do not divide by its values.
Thus at a missing \(P\)-root \(\delta_r=-\beta_r^0\);
at a present one \(\delta_r=\beta_r-\beta_r^0\), with
the actual projected clean weight \(\beta_r\) of unknown
sign. No positivity of a raw physical coefficient is used.

## 3. Both causal cuts and the same fixed quartic

Take actual class sums \(\pi\) and insertion \(E\) at the
earliest physical forward representative of each class.
As before this makes \(\pi N E\) lower triangular in retained
reverse order and \(Q_0=I-E\pi\) commutes with the clock and
has image \(U_r\). Let \(\Omega,\Lambda\) be the respective
parts of \(K\) with first real head reps strictly before and
after \(i_a\), \(j=\deg\Omega\), and put
\[
         T=J[xP],\qquad S_{\rm int}(x)=\int_x^1(1-t)P(t)\,dt .
\]
The true \(A(C\Theta)\) and \(K_A(C\Theta)\) vanish on the
whole earlier physical prefix. The latter's actual diagonal
value at \(i_a\) is nonzero, so its pure \(F_8\) scalar
coefficient of \(H_8\) is nonzero. Normalize by it.
Multiplying the profiles only on off-pole heads gives
\[
  L^2 T+P U_4=\Omega A_*,\qquad
  L^2H_8+P U_5=\Omega C_*,\qquad
       \deg A_*\le9-j,\quad \deg C_*\le10-j ,
\]
where the true \(F_7,F_8\) bands give the degrees of
\(U_4,U_5\). At every \(P\)-root
\(C_* T=A_* H_8\).

For the reverse step use the actual weighted input
\(b(1-c)\Theta\), **not** \(b(1-c)P(c)\) on heads.
The unweighted factor has true grade six with model
\((1-x)P\). Integration by parts paired against each
genuine \(E_6\) vector is paid by the \(6+7=13\)
products, and gives
\(A^*(b(1-c)\Theta)-b S_{\rm int}(c)\in M_7^0\).
Its literal terminal coordinate is zero by \(Ae_s=0\).
The discarded input is in \(U_r\subset M_5\), so its
true advance projects in \(W\mathcal P_3\).
Thus the projected error is \(W R_4\) with \(\deg R_4\le4\).
The projected input lives only at the origin and \(a\);
the origin column is zero from the literal first
forward row. Consequently there is a true reverse zero
on the late heads and on every present \(P\)-root clean,
all after \(i_a\) in first-debut forward order.

Use the actual auxiliary polynomial
\[
     R_* = L B_1 S_{\rm int}+P_U R_4 .
\]
It vanishes at all late heads, by their exact
\(\beta_{\rm h}/W_{\rm h}\); its degree is at most
\(9-t=m-5\). Write \(R_*=\Lambda B_*,\
\deg B_*\le j-5\).
At every \(P\)-root, present or missing, the exact
ordinary deviation compensates the reverse term:
\[
          R_*(r)=-\beta_r^0 S_{\rm int}(r)P'(r)K(r)/
                                       [\kappa L(r)^2] .
\]
For a missing root the \(P_U\) term is zero and
\(\delta_r=-\beta_r^0\). For a present root use the actual
reverse zero \(W_r R_4(r)=-\beta_r S_{\rm int}(r)\),
its actual signed value \(\kappa L(r)^2/[P_T'(r)K(r)]\),
and \(\delta_r=\beta_r-\beta_r^0\).
These fixed sample values are nonzero, so \(j\ge5\).
The true forward evaluations now give exactly
\[
        \kappa A_* B_*=F_a,\qquad
        F_a(r)=-\beta_r^0 P'(r)S_{\rm int}(r)T(r)\quad(P(r)=0).
\]
The product has degree at most four and the five fixed
values determine it. This is the exact same paired
fixed-root polynomial in the earlier \(M_4\) and \(M_5\)
proofs, now paid from an **18**-dimensional trace with
the genuine quartic reverse cap.

## 4. Verified fixed exits and actual extra scalar test

For \(j\ge8\), \(\deg A_*\le1,\ \deg C_*\le2\), so the
[fixed five-point rank](../dirk14-m5-disjoint-invariant-quintic-identity/README.md)
contradicts the nonzero product. For \(j=7\) the same
fixed quadratic-factor resultant applies with degrees
\(2,2,3\) for \(A_*,B_*,C_*\).

For \(j=5,6\), use **every** degree-at-most-five scalar
\(R\) with \(R(0)=0\) and \(L R=J_0P\) on earlier heads
for an affine \(J_0\). The actual grade-five
\(R(c)-J_0(c)v-R(\tau)H\) vanishes on the whole strict
prefix before \(i_a\). At that physical clean pivot its
true \(F_7\) commutator and nonzero real diagonal force
\(R(a)=0\). Both its primitive and its once-shifted
primitive then vanish there by the true \(F_6,F_7\) errors.
This proves exactly the paid \(R(a)=JR(a)=J[xR](a)=0\)
test used by the
[earlier five-head affine/constant proof](../dirk14-m4-rank-three-corefree-one-core-no-pole-exclusion/README.md),
§2, whose separate \(\theta=0,a\) choices are retained.
It exits \(j=5\). For \(j=6\), the fixed linear norm
in the constant case and the
[two affine norms](../dirk14-m5-disjoint-affine-inactive-nondivisible/README.md),
§3, apply to the same \(F_a\). In the affine second
norm the true \(A\)-image on earlier heads is in the
\(F_6\) error strip; multiplying by \(L^2\) has degree
at most eight before division by the six-head hull,
exactly as in that proof. No higher reverse or scalar
payment is being imported.
These cases exhaust the actual no-active-pole identities.

~~~sh
bash replay.sh
lean -j1 OneOneNoPole.lean
sha256sum -c SHA256SUMS
~~~

The scalar module independently checks the present and
missing-root compensation without divisions. The
script pins and reruns the independent fixed rank,
factor and affine quotient norms. The forward profile
construction, actual folded weighted read and real
chronology are mathematical.

