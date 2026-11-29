# A receiving midpoint cannot replace the right endpoint in the truthful R5 splice

This excludes a new **20-stage real chart** obtained from the exact
[21-stage witness](../erk12-twenty-one-real/README.md). The scalar
site at primal clock one is omitted, and its forward merge is
replaced by the midpoint merge. The extra midpoint scalar receiver
may receive arbitrary chronological innovations but does not
transmit. The result allows signed masses and exterior scalar or
reverse clocks, including the exceptional exterior reverse clock
\(r=3/2\). It is not a general exclusion of 20 stages.

## Actual physical change

Use the unchanged nine forward rows and quartic decoder \(D_F\).
The appended midpoint row was formed with the old cubic decoder.
The difference between these two decoders has image in the
degree-at-most-four subspace with zero endpoint values, mean, and
first moment. That subspace is spanned by
\(X(X-1)(X^2-X+1/5)\), a polynomial symmetric about \(1/2\)
with zero mean, so its integral to \(1/2\) is zero. Thus the
nontransmitting scalar midpoint literally folds with that ninth
forward row, while the nontransmitting scalar origin folds with
the forward origin.

Take eight distinct live scalar nodes, including primal \(0,1/2\)
but not (1), exact through degree eleven. Put \(y=1-x\).
The six other sites, called active, may precede the midpoint
receiver in any chronological order; it may occur earlier as
long as none of its impulses leave that row. The origin also
does not transmit. These restrictions ensure the two stated
forward fusions. Work with the exact signed-transpose attachment
\(B=(I-TE)D_F\).

Take a strict three-row RK3 reverse bank at distinct \(0,a_R,b_R\)
with nonzero last weight, append its actual output at reverse
clock one, and append a fifth row at \(r\ne0,1\).
For the original scalar masses \(\mu\) and
\(\kappa=r^2(3-2r)\), this fifth row uses
\(\kappa\mu_1,\kappa\mu_2,r^2(r-1)\) on the two nonzero
raw clocks and the old output, and fixes its origin tap by its row
sum \(r\). The RK3 identities then give the actual clock-moment
reads \(Ac=r^2/2, Ac^2=r^3/3,A^2c=r^3/6\).
The decoder \(D_R\) is degree two through the physical truthful
observations \(0,1,r\). All three reproduce every word through
length three, and \(D_R\) reproduces the nominal word polynomial
through length two.

The four nonorigin negative copies are prescribed to merge with
their scalar twins, so their clocks must occur on the scalar
mesh, with repeats permitted when the signed alignment is lawful.
The negative old reverse origin (primal clock one) has its
reverse column entirely zero: scalar receivers use the positive
copy for that old coefficient. Because it has no transmitted
taps, its primal row is \(I_1D_F\), the actual earlier forward
endpoint. This replaces the missing scalar twin without paying
another stage. The raw \(9+10+8\) rows thereby have the intended
width \(9+5+8-2=20\). The extra merge is a physical row identity,
not a presumed zero of a numerical order test.

## Necessary ordinary source modes

In the actual nine-row forward bank let
\(z=2X-1\), \(h_0=X(X-1)z\), \(h_1=X(X-1)z^3\), and
\(K_*(X)=4X(1-X)\). The size-six discrepancies span
\(\langle h_0,h_1\rangle\); including nonunary size seven gives
\(U=h_0\mathbb R[z]_{\le3}\).
For each size-six discrepancy \(h\), its unary parent's discrepancy
is \(I_{1/2}h\,K_*\) modulo \(U\). These are the unchanged exact
forward identities of the 21-stage witness.

The scalar stage experiences the exact primitive correction
\(I_yD_R+\sum_{j<i}\Gamma_{ij}(\text{site}_j-
\operatorname{eval}_{y_j}D_R)\).
The same signed-transpose source identity as in the
[eight-site R5 proof](../erk12-twenty-eight-site-five-reverse-exit/README.md)
applies:
\[
 \mathcal{R}_h(W)=\sum_i\lambda_i[h(x_i)(LW)_i-(I_{x_i}h)W_i].
\]
The plus and minus old copies cancel; two erroneous branches cannot
occur through twelve. All contexts of length at most two have
honest scalar value and primitive, and pay by Fubini.
Write
\[
 \delta_i(\sigma)=-I_{y_i}\sigma+\sum_{j<i}\Gamma_{ij}\sigma(y_j),
\quad
 C_{h,j}=\sum_i\lambda_i h(x_i)\Gamma_{ij},
\quad
 \mathcal{E}_h(f)=\sum_jC_{h,j}f(y_j)
                   -\sum_i\lambda_i h(x_i)I_{y_i}f .
\]

The actual nominal-zero and clock-only tests used below are as
follows; their short ancestor contributions are not presumed
individually zero beyond length two.

* Pure clock words \(Y^3,Y^4,Y^5\) have true scalar values and
  degree-two old discrepancies of excess
  \(q=Y(Y-1)(Y-r)\) times all quadratics. These are linear
  combinations of clock-only ancestral contexts in \(X=1-Y\).
  Any multiplication by a nonconstant clock is realized by adding
  leaves at the first parent, so no intervening unary source is
  introduced. For either size-six source, these tests force
  \(\mathcal{E}_h(q\mathbb R[Y]_{\le2})=0\).
* Take a length-three nominal-zero old word combination \(d\)
  with \(m=\mu d\ne0\). Such a combination exists: on the initial
  three rows \(A^2c=0\), so use \(A^2c-c^3/6\) if \(\mu c^3\ne0\),
  or \(Ac^2-c^3/3\) otherwise, since the latter has mean
  \(a_R/6\ne0\). The true old observations of \(d\) are zero
  at \(0,1,r\), so \(d\) and \(Ld\) are zero at **all**
  scalar sites. On the old bank \(Ld\) has values \(0,m,\kappa m\)
  at those three observations. Normalize \(d\) so the old
  discrepancy of \(Ld\) is
  \(p_r(Y)=Y[2r+(1-2r)Y]\).
  The \(Ld\) length-four context forces \(\mathcal{E}_h(p_r)=0\);
  its otherwise intervening unary size-seven source at \(d\)
  contributes zero. The context \(X Ld\) at length five gives
  the additional quadratic \(Y(Y-1)\) when \(\kappa\ne0\).
  Its size-seven parent is skipped by the first clock, and any
  possible size-eight contribution at \(d\) is zero.
* In particular every \(\delta(q)\), \(\delta(p_r)\), and
  \(\delta(Yq)\) is orthogonal to \(\lambda U\) on the active
  sites. For \(p_r\) use \(Ld\) and the zero \(d\) context;
  for \(q,Yq\) use the independent pure clock contexts
  \(Y^3,Y^4\), whose differences are \(q\) and
  \((Y+1+r)q\). The size-seven sources used in \(U\) are
  nonunary, so do not contain size-six sources.
* The genuine size-eight bush at context \(Y^3\) adds
  orthogonality of \(\delta(q)\) against \(h_0z^4\).
  Its discrepancy is monic of degree seven and vanishes at
  \(0,1/2,1\), since the corresponding forward decoder reads
  evaluate that bush at its actual clocks. All its children
  are leaves and any later ancestor source has length at most
  two. Thus its class modulo \(U\) is a nonzero multiple
  of \(h_0z^4\).

For these same three actual excess directions, use the true coupled
tests starting with the size-six source at \(LW\), together with
its unary size-seven parent at \(W\).
For \(W=Y^3\) or \(Y^4\) there is no further interfering size-eight
source, since the rest of the context is clock multiplication
or identity. For \(W=Ld\) the further unary size-eight source
at \(d\) has zero contribution. The scalar value of \(W\) is
true in all these cases, with scalar primitive defect \(\delta\).
On \(LW\) that defect is propagated by the innovation column and
subtracted in the weighted source; the parent adds its \(K_*\)
part modulo the already paid \(U\). Thus the actual coupled
equation, for \(h=h_0,h_1\), is
\[
 \mathcal{E}_h(Iw-D_R LW_\mathrm{old})+
 \sum_i\big[C_{h,i}-\lambda_i H_h(x_i)
           +\lambda_i I_{1/2}h\,K_*(x_i)\big]\delta_i=0,
 \qquad H_h=I_Xh .
\tag{1}
\]
The old discrepancy in (1) vanishes at \(Y=0\) and has degree
at most five. The midpoint coefficient in the sum is exactly
zero: its \(C\) vanishes, while
\(H_h(1/2)=I_{1/2}h\) and \(K_*(1/2)=1\).
The origin coefficient is also zero. Nevertheless the midpoint
mass still enters the moment conditions defining \(C\).

## A rank-one update for the midpoint mass

Let \(N(z)=\prod_\mathrm{active}(z-z_i)\). The six distinct active
nodes have \(h_0(x_i)y_i\ne0\). The \(U\)-orthogonality and
one additional bush test give
\[
 \delta_i(\sigma)=\frac{A_\sigma+B_\sigma z_i}
                        {\lambda_i h_0(x_i)N'(z_i)},\qquad B_q=0.
\tag{2}
\]
The cardinal interpolation identity giving (2) is that the
top coefficient of degree-five interpolation is
\(\sum_i p(z_i)/N'(z_i)\). The five powers through degree four
annihilate just the constant numerator in (2).

Use \(M\) for the midpoint and \(m_h=H_h(1/2)\).
Suppose \(\mathcal{E}_h(f)=\epsilon_h f(r)\) on
\(Y\mathbb R[Y]_{\le4}\); in the regular case \(\epsilon_h=0\).
By exact scalar Fubini, its integral right hand side is
\(\sum_i\lambda_i H_h(x_i)f(y_i)\).
The missing midpoint evaluation can be moved onto the six active
sites by the ordinary interpolation of \(f(Y)/Y\). Explicitly,
put
\[
 d_i=\frac1{y_iN'(z_i)},\qquad
 \ell_i=-\frac{y_MN(0)}{y_i z_iN'(z_i)}.
\]
Then \(f(y_M)=\sum_i\ell_i f(y_i)\), and \((d_i)\) spans the
left nullspace of active evaluation for this five-dimensional
polynomial space. Hence on the active sites
\[
 C_{h,i}=\lambda_iH_h(x_i)+\lambda_Mm_h\ell_i+
       \theta_h d_i+\epsilon_h \mathbf{1}_{y_i=r}.
\tag{3}
\]
The indicator is only needed in the exceptional case, when
\(r=3/2\) is an active scalar site.

Define two tested linear forms on (2) by
\[
 D(\delta)=\sum_i d_i\delta_i,\qquad
 K(\delta)=\sum_i(\lambda_iK_*(x_i)+\lambda_M\ell_i)\delta_i .
\]
They are independent, even if any masses are negative.
To verify this put \(w_i=\lambda_i y_i(1-z_i^2)\),
\(w_M=\lambda_My_M\), and
\(S_j=\sum_i z_i^j/(w_iN'(z_i)^2)\). Since
\(K_*/h_0=-4/z\), their determinant, up to nonzero factors, is
\[
 S_0+w_M N(0)^2(S_0S_{-2}-S_{-1}^2).
\]
For a direct justification of nonvanishing, let \(G\) be the
six-square active Vandermonde Gram with weights \(w_i\),
in degrees \(0,\ldots,5\). It is nonsingular. Its inverse entries
at \((5,5),(0,0),(5,0)\) are
\(S_0,N(0)^2S_{-2},-N(0)S_{-1}\) by interpolation.
The determinant above is the \((5,5)\) cofactor of
\(G+w_M e_0e_0^{\mathsf T}\) divided by \(det G\):
expand \(det(G+w_M e_0e_0^{\mathsf T}+t e_5e_5^{\mathsf T})\)
to first order in \(t\). Its leading five-square block is
positive definite from the exact continuous moment integral of
\(y(1-z^2)\) times squared polynomials. All its moments through
degree eight use scalar degree at most eleven, and the original
primal origin carries no such moment. This proof does not
divide by the determinant of the updated six-square Gram.

Let \(l\) be the last active site. One has \(C_{h,l}=0\),
even if the midpoint receiver comes later, because \(h\) vanishes
there. If \(\epsilon_h=0\), this fixes
\(\theta_h=\theta_h^0=-(\lambda_lH_h(x_l)+
\lambda_M m_h\ell_l)/d_l\).
For any latest site the two coefficient pairs
\((\theta_h^0,m_h)\) for \(h=h_0,h_1\) are independent:
\[
 H_{h_0}=(1-z^2)^2/32,\qquad
 H_{h_1}=(1-z^2)^2(2z^2+1)/96,
\]
so their ratio at \(z_l\ne0\) differs from the midpoint ratio
\(1/3\), and \(d_l,\lambda_l,H_{h_0}(x_l)\) are nonzero.

## Regular mixed clock

If \(r\ne3/2\), both quadratics above occur and their span
together with \(q\mathbb R[Y]_{\le2}\) is
\(Y\mathbb R[Y]_{\le4}\). Thus \(\epsilon_h=0\).
Equations (1) and (3) reduce to
\(\theta_h^0D(\delta)+m_hK(\delta)=0\).
The two coefficient pairs and the two tested linear forms are
independent, so both \(\delta(q)\) and \(\delta(p_r)\) vanish
on the active sites. At the first active reverse clock \(a\)
these are \(-I_a q\) and \(-I_a p_r\).
Their exact difference satisfies
\[
 I_a q-\tfrac12 I_a p_r=a^3(a-2)/4 .
\]
As \(a\ne0\), this forces \(a=2\), then \(r=2\) from \(I_a p_r=0\).
But the first observation of \(q\) at \(a=r\) is zero, and
at a second active \(b\ne0,a\) the remaining primitive
\(I_b q=b^2(b-2)^2/4\) is not zero. This also covers exterior
real clocks in the regular branch.

## Exceptional mixed clock and exact elimination

For \(r=3/2\) the row is the actual
\((3/8,0,0,9/8)\), and \(p_r=-2Y(Y-r)\); the extra quadratic
from \(XLd\) disappears.
The four paid polynomials now span
\(Y(Y-r)\mathbb R[Y]_{\le3}\), exactly the kernel of
evaluation at \(r\) in \(Y\mathbb R[Y]_{\le4}\).
This proves the stated \(\mathcal{E}_h=\epsilon_h\operatorname{ev}_r\).

In (3), if \(l\ne r\) retain \(\theta_h=\theta_h^0\).
If \(l=r\) use \(\theta_h=\theta_h^0-\epsilon_h/d_r\).
The coupled equation (1) is therefore
\[
 \theta_h^0 D(\delta)+m_h K(\delta)+\epsilon_h\,\nu(W)=0,
\]
where the common scalar \(\nu(W)\) is the old primitive
discrepancy at \(r\) plus \(\delta_r\), and when \(l=r\) subtract
\(D(\delta)/d_r\). Thus all three \(\delta(q),\delta(Yq),\delta(p_r)\)
lie in the same at-most-one-dimensional line in (2).
The first active clock \(a\) fixes the \(q\)-defect to
\(-I_aq\ne0\), because
\(I_aq=a^2(3a^2-10a+9)/12\) has positive quadratic factor.
The bush test identifies this line as \(B=0\).
Writing \(T_i=\lambda_i h_0(x_i)N'(z_i)\), the first two active
rows consequently require
\[
 T_b I_b F=T_a I_a F
 \quad
 (F\in Y(Y-r)\mathbb R[Y]_{\le2},\;F(a)=0).
\tag{4}
\]
There is at most one preceding transmitter for the second row,
so the stipulation \(F(a)=0\) removes its unknown tap.

In reverse coordinates the full nodal polynomial is
\(P(Y)=(Y-1)(Y-1/2)(Y-3/2)Q(Y)\).
Its four degree-eleven orthogonalities give the exact one-parameter
monic quintic \(Q=Q_0+\alpha Q_1\) in [check.py](check.py).
The weights are unique Lagrange integrals. Changing the
derivatives from centered to reverse coordinates by a common
nonzero factor expresses \(T_i\) as a common multiple of
\[
 y_i\,\mathcal{A}_P(y_i),\qquad
 \mathcal{A}_P(t)=\int_0^1\frac{P(Y)-P(t)}{Y-t}\,dY .
\]
Here \(P'(y_i)=(y_i-1)(y_i-1/2)N_Y'(y_i)\) for the reverse
active polynomial \(N_Y\), and
\(h_0(1-y_i)=-2y_i(y_i-1)(y_i-1/2)\), giving the displayed ratio
without an unknown scalar mass.

Apply (4) to \(F=Y(Y-r)(Y-a)\) and \(YF\).
The unweighted primitive determinant has the exact factor
\[
 -a^3b^2(a-b)^2(8ab-18a-24b+45)/480.
\]
When \(a=r\), all three observations vanish and the two full
primitive ratio determinants have gcd \(b^2(2b-3)^2/4\), already
excluded. The \(b=r\) fibre is separately excluded. Otherwise
\(\gcd(Q_0,Q_1)=1\) permits solving \(\alpha=-Q_0(a)/Q_1(a)\).
Divide the second mesh equation only by \(b-a\).
Its resultant with the primitive determinant, after removing
guarded factors, has one irreducible degree-eight factor.
In its field the shared \(b\) gcd has degree one; its gcd with
the exact weighted laws (4) is a unit. The calculation does not
choose unrelated fibres for the two primitive tests.

Replay: `python3 -B check.py` (SymPy).
The exact replay checks the two regular primitive identities,
both exceptional coincidence cases, and the surviving field.
The chart assumes the literal F9 head, the truthful R5 bank and
the prescribed signed folds; neither all possible 20-stage
methods nor charts with an independent transmitted midpoint
profile are excluded.
