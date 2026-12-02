# Twenty explicit stages of exactly order twelve over the reals

This is a strictly lower triangular **20-stage real Runge–Kutta
tableau of exactly order 12**. Its entries are specified by one
isolated real root of six rational equations, followed by the
explicit chronological construction below. In particular, it
improves the [previous exact real upper bound of 21](../erk12-twenty-one-real)
to 20. It does not decide whether 19 stages suffice.

The real root is certified by outward interval contraction.
**Order-12 equalities follow from the algebra and the tree
expansion below**, not from interval residuals containing zero.
Two independently enumerated and independently evaluated literal
rooted-tree audits each check all 7,813 elementary weights through
order 12 as an additional outward verification. The literal
size-13 chain has a strictly positive defect in
\((6.07708,6.07710)\,10^{-9}\), so this tableau has exactly
order twelve. No Lean verification is claimed by this packet.

## 1. The real coefficient prescription and root certificate

Use the actual [nine-stage forward decoder](../erk12-twenty-f9-r4-radau-eleven),
scaled by \(\rho=1/2\). The forward polynomial has degree
at most four, and its exact three evaluation/primitive contacts
are \(X=0,\rho/2,\rho\). With scalar reflected clock \(T=1-X\),
put \(a=1-\rho=1/2\), \(k=(1+a)/2=3/4\), and
\[
      P(T)=K_\rho(1-T)=2(1-T)(a-T)(k-T).
\]
The missing contact \(a\) is not a scalar label. The full real
scalar quadrature has eleven distinct sites. Let \(Y=T/\tau\).
Set the following two normalized parameters to exact rationals:
\[
                   t=0.29894533200634665,\qquad
                   r=1.2835015820054212.
\]
The six unknowns are \(\tau,s,x\) and
\(z_1<z_2<z_3\). The literal regular chronological scalar
sites followed by the terminal two are
\[
  (T_i)=
    (\tau,\tau s,\tau t,\tau r,\tau x,0,z_1,z_3,z_2,k,1).
\tag{1}
\]
Thus the penultimate and last *regular* sites are
\(v=z_3,\ w=z_2\), not the last two raw scalar sites.
An approximate view of (1) is
\[
 (.7222912895,\ .1035159412,\ .2159256094,\ .9270620128,\
   .4253866754,\ 0,\ .1322667744,\ .9201312260,\
   .5826509069,\ .75,\ 1).
\]
This display is not the coefficient prescription.

Let \(N=\prod_i(T-T_i)\),
\(g_i=\int_0^1 N(T)/(T-T_i)\,dT\),
\(\lambda_i=g_i/N'(T_i)\), and
\(\gamma_i=g_i(T_i-a)/(g_1(T_1-a))\).
Set
\[
 \begin{split}
 M(Y)&=st+(st-2s-t^2+t)Y,\qquad
 d_*(Y)=\frac{(2s-t)Y^2(Y-t)}{2M(Y)},\\
 d_1&=-1/2,\qquad d_s=\frac{s(2s-t)}{2(t-2)},\\
 D(Y)&=-1/2+\frac{\gamma_2d_s+1/2}{s-1}(Y-1),
                \qquad D(\mu_Y)=0,\quad \mu=\tau\mu_Y .
 \end{split}
\]
The first three equations of the exact system are
\[
       \int_0^1N=0,\qquad
       D(r)=\gamma_4d_*(r),\qquad D(x)=\gamma_5d_*(x).
\tag{2}
\]
The first gives exact scalar quadrature through degree eleven
by cardinal division; the two others are the genuine fourth
and fifth recipient constraints, not moment surrogates.
The alternative three-by-three linear solve for the monic cubic
with roots \(z_1,z_2,z_3\) is audited separately.

The remaining three equations in \(\texttt{gates.py}\) are the
following explicit algebraic functions, derived from the
[actual old and fifth gates](../erk12-f9-offmesh-interleaved-repeat-jacobi-gates).
Use \(C(Y)=\int_0^Y Z^2(Z-t)^2\,dZ\) and the genuine first-six
regular nodal \(E_6\). The fourth equation is
\[
                   \int_0^1 (N/E_6)(T)(T-a)C(T/\tau)\,dT=0.
\tag{3}
\]
Let \(\widehat C\in P_4\) interpolate
\(\gamma_i C(Y_i)\) on the actual first five regulars.
Write \(b_0=\tau t\), \(d_b=D(t)/\gamma_3\), and
\[
 d_o=\frac{t^2(2s-t)}{2(4st-6s-3t^2+4t)},\qquad
 \ell=\frac{d_o}{D(t)},\qquad
 \nu=\frac{(1-\ell\gamma_3)C(t)}{\widehat C(\mu_Y)}.
\tag{4}
\]
For the actual nine regular cardinal polynomials \(L_i\)
in physical clock use
\[
       B_i=\gamma_i\bigl(\ell\,{\bf1}_{T_i=b_0}+\nu L_i(\mu)\bigr).
\]
Let \(S\in P_4\) be the Riesz representative for weight
\(T(1-T)\) of the functional
\(p\mapsto b_0p(b_0)-\sum_i B_i T_i p(T_i)\).
Let \(J\) be the monic degree-five Jacobi polynomial for this
same weight. Its exact value is zero at \(a=1/2\), and
\(J(k)\ne0\). Put
\[
 \begin{split}
 J_0(T)&=(1-T)^2(T-a)^2/2,\qquad J_*(T)=P(T)^2/(3\rho^2),\\
 U_0(T)&=J_0(T)-\frac{J_0(k)(T-1)J(T)}{(k-1)J(k)},\\
 V(T)&=(T-1)\bigl(S(T)-S(k)J(T)/J(k)\bigr),\\
 R_i&=\lambda_i V(T_i)-B_i,\qquad
 \chi_w=(2(1-w)/\rho-1)^2-1/3 .
 \end{split}
\]
The last two equations are
\[
 \begin{split}
 S(a)&=0,\\
 \lambda_v(J_*(v)-\chi_w U_0(v))R_w
      -\lambda_w(J_*(w)-\chi_w U_0(w))R_v&=0 .
 \end{split}
\tag{5}
\]
The executable takes nonzero-scaled versions of (5). In particular
it factors the exact nonzero
\((1-\ell\gamma_3)(\mu_Y-t)/\widehat C(\mu_Y)\)
from the Riesz coefficients using polynomial divided differences.
The last equation is divided by the two live masses
\(\lambda_v\lambda_w\). The certificate checks the guards on the
entire box, so these changes preserve the actual zeros.

The **exact definition** of the six numbers is the unique zero of
(2), (3), (5) in the closed radius-\(10^{-66}\) box about the
rational decimal centre in \(\texttt{bound.py}\). For the square
system \(F\), the proof constructs a rational invertible
preconditioner \(B\) by inverting a rational midpoint Jacobian.
Outward automatic differentiation checks
\(\|B F(c)\|_\infty<10^{-72}\) and uniformly
\(\|I-B\,DF\|_\infty<10^{-34}\). Thus
\(u\mapsto u-BF(u)\) maps the stated rational box strictly into
itself, is a contraction there, and has a unique fixed point,
a genuine real common zero. All divisions are uniformly live.
The scalar clock gap exceeds .0069, off-mesh clearance exceeds
.07, all eleven signed scalar masses have magnitude above .0028,
and the original seventh-input determinant exceeds \(2.8\cdot10^{-6}\)
in magnitude. There are eight positive and three negative
scalar masses. The exact terminal fold-source ratio separation
exceeds .015, and \(|R_w/\lambda_w|>.93\).

## 2. Why the root pays the original reverse rows

Raw reverse chronology consists of a positive/negative old origin
pair, the actual scalar first and second histories \(1,s\) in
normalized clock, a positive/negative pair at the nonzero
old clock \(t\), the distinct-response scalar mate at \(t\), and
the remaining scalar receivers in (1). Pair masses are \(+1,-1\).
The two old \(t\) rows are actual strict combinations of the first
two earlier nonzero scalar histories with old-origin compensation.
The two equal pairs are literal history identities. The old \(t\)
and real scalar \(t\) appear at the same physical clock but have
different \(d=LY-Y^2/2\), separated by more than .0046.
Here \(L\) is the normalized reverse primitive; its physical
version is \(\tau L\).

The lower shape is earned through true entering rows, not imposed
after the reverse calculation. Set \(\alpha=t/[2(t-2s)]\), use
\(Ld=\alpha(Y-1)d\),
\(LY^2-Y^3/3=e(Y)d\), and determine the two quadratics
\(G,H\) from the actual first, second and old \(t\) rows for
\(LY^3-Y^4/4=Gd\), \(L(Yd)=Hd\). The symbolic preceding
packet proves the two genuine quartic equations at the repeated
\(t\) for its own unequal \(d_b\); the original row is solved on
the earlier three actual nonconstant donors. At \(r\), its original
fourth receipt is exactly (2). The first five nonconstant donors
are \(1,s,t_{\rm old},t_{\rm scalar},r\) and have full rank on
\((Y,Y^2,d,Y^3,Yd)\). All regulars have \(d=D/\gamma\).
Every through-four defect is consequently reproduced with
regular multiplied degree at most \(j-1\) for its length \(j\).

The additional fifth primitives are \(LY^4-Y^5/5\) and \(L(Y^2d)\).
Interpolate the two multiplied discrepancies on the first five
actual regular recipients. The genuine donor equivalences of the
linked symbolic proof give exactly (2)'s \(x\) law for old-trace
compatibility, and (3) for the actual sixth row's one missing
fifth equation. No future placeholder is used: it solves five
lower and one new actual primitive on six earlier nonconstant
donors. The fifth and sixth donor residual vectors are independent
by the certified determinant. Thus all remaining regulars can
solve all seven original lower/fifth input features on their
first seven actual columns. Keeping the row sum \(L1=Y\)
uses the original old origin. The fifth cofactor space is \(P_4\)
with exact old trace (4), and all through-five discrepancies
have regular cofactor degree at most \(j-1\) at length \(j\).

For completeness, the high completion is as follows. The
actual size-six sources of the forward bank are
\[
 H_6=K_\rho\langle1,(2X/\rho-1)^2\rangle .
\]
Use their first source and the second minus one third of the
first. Their continuous primitives in reflected coordinates
are \(J_0,J_*\). From (5), \(U_0,J_*,V\) all have the three
factors of \(P\), and their quotients have degree at most three.
For \(h=0,*\) define on the original regular columns
\[
  \xi_h(i)=\lambda_i U_h(T_i)+q_h R_i,\qquad
  q_h=-\lambda_w U_h(w)/R_w,\qquad U_*=J_* .
\]
On the genuine old \(t\) column use coefficient \(q_h\);
the origin coefficient is determined by the row sum. The
leading cardinal identity
\(\lambda_iP(T_i)/\gamma_i={\rm const}/E_9'(T_i)\)
and the definition of \(B_i\) make these covectors zero on
all nominal-zero inputs through five. On each genuine pure
power \(T^j\), \(1\le j\le5\), the definition of \(S\) and
Jacobi orthogonality make \(\xi_h\) pay the true continuous
primitive by Fubini. All products used in that step have degree
at most eleven. Thus these are exact desired original
through-five covectors. They are zero on the last regular
\(w\); (5) says their penultimate column \(v\) has exactly
the ratio \(\chi_w\) required by the only real later
transmitting source \(w\).

The actual base backward rows already agree on all
through-four inputs by the through-five cofactor degrees.
Their differences from the desired rows are therefore in
the two-dimensional nullspace of the original first-seven
frame on the nine nonconstant columns before \(w\).
Only the last receiver can use the null direction with unit
coefficient on \(v\); (5) makes its correction pay both
covectors there. The remaining differences use only the
earlier shared null direction. The real penultimate and last
receivers on that direction have a two-by-two weighted solve
with nonzero determinant, by the masses and their source
ratio difference. These are causal corrections preserving
all original through-five words. The literal builder solves
these same top debts independently on the actual inputs
\(Y^5,Y^3d\) and the true corrected fifth primitive.
Its live action minors give the same exact corrections.
That is why the two full \(H_6\) weighted length-six
payments are exact. The additional outward audit enumerates
all 127 original clock/unary words through length six,
including 128 separate length-six/source combinations.

## 3. Algebraic sufficiency for every original rooted tree

Write \(D_F\) for the scaled forward decoder, \(E\) for evaluation
on the raw suffix clocks, \(I_X\) for continuous integration
from 0 to the suffix clock, and \(S_A\) for the actual signed
transpose of the physical reverse primitive. The raw primal
attachment is \((I_X-S_AE)D_F\); its causal trailing block is
\(S_A\). The forward output weights are zero before folding.
For a tree \(\theta\), let \(g_\theta\) be its nominal derivative
monomial and define \(h_\theta=g_\theta-D_F\Phi_{\theta,F}\).
The true suffix incoming defect is
\[
              (S_A E-I_X)h_\theta+S_A e_\theta,
\]
where \(e_\theta\) is the actual suffix derivative error.
All errors through size five vanish by the verified forward
decoder identities.

Through ordinary size twelve, a rooted tree can have at most
one child of size at least six at any vertex. Following that
unique path therefore gives only linear error terms. Let its
path be \(t_0,\ldots,t_m\) down to a bottom with only small
children. Let \(P_j\) be the ordinary nominal product of the
other sibling primitives at its \(j\)-th vertex, and
\(W_0=1,\ W_{j+1}=\tau L(P_jW_j)\) in reflected coordinates.
After transposition, the original weighted error is the sum of
the bottom term \(W_m h_{t_m}\), interior terms
\(W_j(h_{t_j}-P_j I_X h_{t_{j+1}})\), and the initial term
\(-P_0 I_X h_{t_1}\). The respective continuous nominal
\(W_j\)'s telescope by Fubini. The whole scalar rule
integrates these nominal terms through degree eleven.
The initial term has no reverse defect. The old signed pairs
cancel on all actual words.

At each interior junction the indicated source difference
vanishes at the **three literal forward contacts**: the
nominal small-sibling factors are actual there, and both
evaluation and primitive of the decoder are the true
forward stage reads. After division by \(K_\rho\) its degree
is at most \(2+\deg P_j\), since the pure leading polynomials
cancel. A word of length \(\ell\) there has
\(\ell+\deg P_j\le5\); its cofactor degree \(\ell-1\)
makes the product degree at most six. At the bottom of
size \(n\), the quotient by \(K_\rho\) has degree at most
\(n-4\), and for \(\ell\le5\) the product has degree at most
\(n+\ell-5\le7\). The leading nine-site pairing kills
all of these polynomial products, including clock marks
since \(X=1-\tau Y\). The only remaining case is a true
size-six bottom with a length-six word. It is exactly the
two original \(H_6\) payments above. This proves all original
rooted equalities through ordinary order twelve, including
all non-unary trees, independently of the interval tree census.

## 4. Literal chronology, strictness, and replays

The raw count is \(9+4+11=24\). Add a tap to each unused
negative old column where needed for equality with the
normalized column of its own scalar mate, compensated by
the opposite tap on its prior equal positive old column.
These changes preserve all reverse words by induction on
causality, since the paired old histories are exactly equal.
The old negative origin and old negative \(t\) thus have the
same incoming primal rows as the true scalar origin and
true scalar \(t\) respectively. The two last reverse sites
\(k,1\) have the complete literal primal rows of the forward
midpoint and forward origin: the final reverse row has no
tap on the penultimate terminal site. All four normalized
column or contact identities give same-row folds with
strict chronological support. Redirect every outgoing
coefficient through its surviving row and sum each merged
output weight. This preserves all elementary weights by
root recursion and leaves exactly 20 distinct strict rows.
The final output has eight positive, five negative and
seven zero weights. Coefficients are not claimed to be
well conditioned for practice: the largest \(|A|\) lies
between 46030 and 46031.

Use Python 3 with python-flint; the forward exact profile
source is SHA-256 pinned from its repository folder. Set
RK_RESEARCH_DIR to the canonical ai-generated/research
directory when running the packet elsewhere.

    sha256sum -c MANIFEST.sha256
    python3 -B bound.py | cmp - bound.log
    python3 -B scalar_check.py | cmp - scalar.log
    python3 -B literal.py | cmp - literal.log
    python3 -B physical.py | cmp - physical.log
    python3 -B front_check.py | cmp - front.log
    python3 -B trees.py | cmp - trees.log

The mathematical low and high gate identities used in
sections 1–2 are independently replayable by the adjacent
Jacobi-gates packet. These sources contain the entire exact
coefficient prescription; no optimization or fitted numeric
tableau is needed to reproduce it.
