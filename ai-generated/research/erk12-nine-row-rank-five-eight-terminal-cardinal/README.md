# The terminal cardinal excludes the literal rank-\((5,8)\) witness

**Scoped result.** The exact 11-row continuation marked
\(\mathbf D=0\) in [the fixed-prefix rank-\((5,8)\) packet][witness]
cannot extend to a real 19-stage order-twelve tableau with that
rank pair and \(\mathbf D=0\) on all stages. This closes the
\(\mathbf b\odot\mathbf e=0\) escape and subsumes [the earlier
conditional witness obstruction][paid]. It applies only to this
literal witness. Other \(\mathbf D=0\)
histories and the \(\mathbf R=0\) histories are not excluded.
The unrestricted real ERK12 interval stays 19–20.

The useful principle is that a paid literal terminal coordinate has
a uniquely determined polynomial part. On any earlier prefix,
the restriction of that polynomial must therefore be in the
restriction of the actual pure space. Here just four physical
rows make that requirement inconsistent.

## 1. Determine the actual terminal model from paid tests

Use the normalized unit-clock witness \(T=A/\rho\) for real
\(\rho\ne0\), with \(X=\operatorname{diag}(\mathbf x)\),
\(\mathbf x=T\mathbf1\), and \(C=\rho X\). Let \(E_j,F_j\) denote
the true numerical and pure spaces at grade \(j\), counting a
tree of size \(j+1\) as grade \(j\). The [paid rank-\((5,8)\)
flags][ledger] give \(b_{19}\ne0\) by terminal trimming and
\(c_{19}=1\) by first-adjoint alignment and the zero final column.
Their exact annihilator is
\(\operatorname{Ann}E_6=\boldsymbol\ell\,\mathcal P_3(c)\).
The quadratic backward residual
\(\boldsymbol\ell^{\mathsf T}=2\mathbf b^{\mathsf T}(I-C)A-\mathbf b^{\mathsf T}(I-C)^2\)
vanishes in the last coordinate by the same zero column and
\(c_{19}=1\). It follows that the literal terminal vector
\(\boldsymbol\delta_{19}\) belongs to \(E_6\). Its polynomial
model satisfies
\[
 \boldsymbol\delta_{19}=p(C)\mathbf1+\mathbf f,\qquad
 \mathbf f\in F_6,\qquad \deg p\le6 .
 \tag{1}
\]
Such a decomposition always exists in the rooted space. The first
physical row has clock zero and kills all pures, so \(p(0)=0\).
For each \(q\) of degree at most five, the test
\(\mathbf b^{\mathsf T}q(C)\) kills \(F_6\) and evaluates \(p\)
by exact quadrature, at total grade \(6+5=11\). Hence
\[
                  \int_0^1 p(t)q(t)\,dt=b_{19}q(1).
 \tag{2}
\]
These are precisely the origin-plus-six-moment tests in the
generic endpoint separator (take \(d=r=6\)). They separate all
seven polynomial directions, so the model is unique. Over the
reals this also follows by writing a homogeneous solution as
\(tq(t)\) and testing against \(q\).

In (2), take \(q(t)=(1-t)s(t)\) with \(\deg s\le4\). Then
\(p(t)/t\) is the degree-five orthogonal direction for the weight
\(t(1-t)\). The constant test in (2) reads \(b_{19}\ne0\) but
kills every pure; thus the model is nonzero. The weighted
degree-four Gram is positive definite, so \(p\) is a nonzero
multiple of the polynomial \(p_*\) below:
\[
 \begin{aligned}
 J(t)&\coloneqq (2t-1)\bigl(33(2t-1)^4-30(2t-1)^2+5\bigr),\\
 p_*(t)&\coloneqq tJ(t).
 \end{aligned}
 \tag{3}
\]
In particular its coefficient is nonzero: the constant test in (2)
reads \(b_{19}
e0\), whereas it reads zero on every pure.
One direct check of the orthogonality is the Rodrigues identity
\((t^6(1-t)^6)^{(5)}=-90t(1-t)J(t)\). Expanding both sides gives
the coefficients \(720,-15120,100800,-302400,453600,-332640,95040\)
at powers 1 through 7. Integration by parts five times then
uses the vanishing derivatives through order four at both endpoints.
No test beyond order twelve was used in earning this model.

## 2. Read the same pure combination on four actual rows

Use the genuine grade-six basis for \(\mathbf D=0\) from
[the local witness][witness]. Besides
\(\mathbf d,\mathbf e,X\mathbf e,X^2\mathbf e,\mathbf z,X^3\mathbf e\),
its only columns are \(\mathbf w=TX^2\mathbf e\) and the primitive
residual \(\mathbf R\). The earlier six columns all vanish on
physical rows 8–11, which have normalized clocks
\(1,1/2,1/4,2/5\), respectively. The literal head entries give
\(w_8=R_8=R_9=0\) and \(w_9=-1/1728\). These are the head
profiles, not conditions imposed on the later tableau. For example,
the five nonzero summands in \(w_9\) give the exact sum
\(-1/720-13/17280-7/576+1/360+7/640=-1/1728\).
At row 8 the two contributions from clocks \(2/3\) and \(1/3\)
sum to \(-1/120\), and the remaining contributions to \(1/120\).

Restrict (1) to the four rows. The literal terminal coordinate is
zero at each one. At row 8 all grade-six pures vanish, so
\(p_*(\rho)=0\) and \(J(\rho)=0\).
At rows 9–11 the vector of \(p_*\) values lies in the span of
the same two columns \(\mathbf w,\mathbf R\). Consequently
\[
 \det
 \begin{pmatrix}
 p_*(\rho/2)&w_9&0\\
 p_*(\rho/4)&w_{10}&R_{10}\\
 p_*(2\rho/5)&w_{11}&R_{11}
 \end{pmatrix}=0 .
 \tag{4}
\]

The two tail residues and the needed entries of \(\mathbf w\)
follow from the actual grade-six identities
\[
 \begin{gathered}
 (T\mathbf s)_i=-3K(x_i)^2-18R_i,\qquad
 (T\mathbf v)_i=\int_0^{x_i}V_0(u)\,du+\tfrac32 w_i+R_i,\\
 K(t)=t(t-\tfrac12)(t-1),\qquad
 V_0(t)=K(t)(t-\tfrac13)(t-\tfrac23),\qquad
 \int_0^t V_0(u)\,du=t^2(t-1)^2(3t^2-3t+1)/18 .
 \end{gathered}
 \tag{5}
\]
Here \(\mathbf v=V_0(X)\mathbf1\) and
\(\mathbf s=\mathbf h-18\mathbf v\) are the actual prefix-zero
vectors of the witness. The stated identities are used only at
rows 10 and 11,
where \(d_i=e_i=z_i=0\); the older nonzero coordinates keep their
original profiles. At 10 both incoming combinations are zero.
At 11 their images are \(s_{10}=9/512\) and \(v_{10}=5/3072\)
because \(T_{11,10}=1\) and the head has zero entries.
Thus
\[
 R_{10}=-3/8192,\qquad
 R_{11}=-3/(2\cdot5^6)-1/1024 .
 \tag{6}
\]
This also derives the residues directly from the audited witness
coefficients, without re-enumerating any trees.

## 3. The two required polynomials are coprime

Write \(F(t)\) for \(5^6/t\) times the determinant in (4) with
\(t\) in place of \(\rho\). After taking out the common \(t\)
from the first column, \(F\) has degree at most five and
coefficients in \(\mathbb Z_{(5)}\), the rationals with denominators
prime to 5. Indeed \(w_9,w_{10},R_{10}\) are in this ring;
\(5^6 R_{11}\) and \(5^6 w_{11}\) are in it by (5)–(6);
and \(5^6p_*(2t/5)/t\) is in its polynomial ring.

The following reductions are exact. The first three use
\(w_9=-1/1728\), (6), and the second equation in (5) at
\(x_{10}=1/4\equiv4\), where the primitive of \(V_0\) at \(4\) is \(1\) modulo 5:
\[
 \begin{gathered}
 w_9\equiv3,\qquad w_{10}\equiv2,\qquad R_{10}\equiv1,\\
 5^6 R_{11}\equiv1,\qquad 5^6 w_{11}\equiv0\pmod5 .
 \end{gathered}
 \tag{7}
\]
For the second line, \(5^6R_{11}\equiv-3/2\equiv1\).
The leading term of the primitive of \(V_0\) is \(t^6/6\), so
\(5^6\int_0^{2/5}V_0(u)\,du\equiv2^6/6\equiv4\).
These two residues cancel in the equation for \(w_{11}\);
\(5^6v_{10}\equiv0\).

Modulo 5 the quintic is \(J(t)\equiv t^5+2\), directly from
the factored form in (3). In (4) the three corresponding
first-column terms divided by \(t\), with the factor \(5^6\)
applied to the third term for purposes of expansion, reduce to
\(4t^5+1,\ t^5+3,\ 4t^5\). Expanding along that column and
using (7) therefore gives
\[
                  F(t)\equiv2t^5+3\pmod5 .
 \tag{8}
\]
In full, the reduction is
\(2(4t^5+1)-3(t^5+3-4t^5)\). Both \(J\) and \(F\) retain
degree five, and \(F-2J\equiv-1\), so the resultant is a unit
modulo 5. In particular it is nonzero over \(\mathbb Q\), and
the polynomials cannot have a common real root. Since
\(\rho\ne0\), (4) required both \(J(\rho)=0\) and \(F(\rho)=0\).
This contradiction excludes the stated literal witness.

## Replay and scope

From this packet's directory, with SymPy installed:

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B verify.py ../erk12-nine-row-first-profile-departure/verify.py \
  ../erk12-nine-row-rank-five-eight/verify.log
~~~

The small replay parses the pinned literal coefficient data, verifies
the grade-six entries by matrix products, computes the divided
determinant over the rationals, and checks every coefficient's
5-denominator and both full degrees before reduction. It does not
enumerate any trees or formalize the paid rank argument in Lean.
The terminal-model argument can also be used with another prefix
whose true pure restriction is known: it gives the fixed endpoint
cardinal modulo those pures, not the nominal profile of arbitrary rows.

[witness]: ../erk12-nine-row-rank-five-eight/README.md
[paid]: ../erk12-nine-row-rank-five-eight-paid-witness/README.md
[ledger]: ../erk12-nineteen-high-pure-rank/README.md#1-adjoints-and-exact-degree-caps

An independent audit checked the actual terminal cardinal and the paid reflected moments, and recomputed the scaled determinant with neither a degree drop nor a reduction of the unknown scale.
