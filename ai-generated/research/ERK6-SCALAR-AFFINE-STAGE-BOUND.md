# Scalar affine order six requires seven explicit stages

An explicit Runge–Kutta method of order six on every scalar equation
\(y'=a(t)y+g(t)\) needs at least seven stages. The lower bound holds
for the cleared formal conditions over every nonzero commutative
unital ring. The [ordinary seven-stage tableaux](erk-six-ring-witness/README.md#when-seven-stages-suffice)
give equality over the reals, all admissible fields, and the other
ring classes listed there. Thus at orders [five](ERK5-SCALAR-AFFINE-STAGE-BOUND.md)
and six, scalar affine tests already force the ordinary real stage
minimum. This is a written proof, not a Lean certificate.

## Conditions used

Work first over a field in which \(6!\ne0\). Use
\[
 \begin{aligned}
 B_i&\coloneqq\mathbf b^{\mathsf T}\!A^i,&
 \mathbf c&\coloneqq A\mathbf1,& C&\coloneqq\operatorname{diag}(\mathbf c),\\
 \mathbf d&\coloneqq A\mathbf c,&
 \mathbf f&\coloneqq A\mathbf d,&
 \mathbf q&\coloneqq\mathbf d-\tfrac12 C^2\mathbf1 .
 \end{aligned}
 \tag{1}
\]
The independent scalar Taylor coefficients give the palm and
single-primitive conditions
\[
 \begin{aligned}
 B_iC^k\mathbf1&=\frac{k!}{(i+k+1)!} &&(i+k\le5),\\
 B_0C^kAC^\ell\mathbf1&=\frac1{(\ell+1)(k+\ell+2)} &&(k+\ell+2\le6),\\
 B_0CAC\mathbf d&=1/48 .
 \end{aligned}
 \tag{2}
\]
They give the following **sums**, not the individual conditions:
\[
 \begin{aligned}
 B_1C\mathbf d+B_0C\mathbf f&=7/120,\\
 B_1C^2\mathbf d+B_0C^2\mathbf f&=2/45,\\
 B_2C\mathbf d+B_1C\mathbf f+B_0CA\mathbf f&=1/60 .
 \end{aligned}
 \tag{3}
\]
To see the sums, take the coefficients of \(a_0a_1g_1\),
\(a_0a_2g_1\), and \(a_0^2a_1g_1\), respectively, where the
subscripts denote Taylor coefficients. Each ordering of the \(a\)'s
gives one summand. The last condition in (2) is the coefficient of
\(a_1^2g_1\). In the exact solution the term for each ordering is
obtained by successive integration from the innermost coefficient
to the outermost.

## A residual row must be nonzero in six stages

The tall condition gives \(B_5\mathbf1=1/720\), so fewer than six
stages are impossible. Assume there are six. Then \(b_6\) and
each immediate subdiagonal entry are nonzero. Define
\[
 \mathbf r^{\mathsf T}\coloneqq B_1-B_0(I-C).
 \tag{4}
\]
We first rule out \(\mathbf r=\mathbf0\). In that case (2) gives
\(B_1C\mathbf d=1/40\) and \(B_1C^2\mathbf d=1/60\).
The first two sums in (3) give \(B_0C\mathbf f=1/30\) and
\(B_0C^2\mathbf f=1/36\), so \(B_1C\mathbf f=1/180\).
Also \(B_0CA\mathbf f=B_1\mathbf f-B_2\mathbf f=1/144\).
The last sum gives \(B_2C\mathbf d=1/240\).

In the first five coordinates, \(\mathbf1,\mathbf c,C^2\mathbf1,
\mathbf d,\mathbf e_5\) form a basis. In fact \(B_2,B_3,B_4\)
vanish on \(\mathbf e_5\), and their matrix on
\(\mathbf c,C^2\mathbf1,\mathbf d\) is
\[
 \begin{pmatrix}
 1/24&1/60&1/120\\ 1/120&1/360&1/720\\ 1/720&c_2/720&0
 \end{pmatrix},
\]
with nonzero determinant \(c_2/62208000\). The first coordinate
separates \(\mathbf1\). Define the two rows
\[
 \mathbf g^{\mathsf T}\coloneqq B_2(I-C)-3B_3,\qquad
 \boldsymbol\rho^{\mathsf T}\coloneqq B_2-\tfrac12 B_1(I-C).
 \tag{5}
\]
The moments just computed give zero on the first four basis
vectors for \(\mathbf g^{\mathsf T}\),
\(\boldsymbol\rho^{\mathsf T}\), and \(\boldsymbol\rho^{\mathsf T}C\).
These rows have zero sixth entry. Moreover
\(\mathbf g^{\mathsf T}\mathbf e_5=0\); its fourth entry therefore
gives \(c_4=1\), since \((B_2)_4=b_6a_{65}a_{54}\ne0\).
Now \(\rho_4=(B_2)_4\ne0\).
The row \(\boldsymbol\rho^{\mathsf T}(C-c_5 I)\) kills the entire
basis, so \(c_5=c_4=1\). Hence \(\rho_5=0\) and
\(\boldsymbol\rho^{\mathsf T}\) kills the basis itself, contradicting
\(\rho_4\ne0\).

## The residual hyperplane forces a repeated abscissa

Let \(\mathcal P_k(\mathbf c)\) be the evaluations of polynomials
of degree at most \(k\) on the clocks. At least four distinct
clocks are needed: otherwise a nonzero \(xP(x)\) with
\(\deg P\le2\) vanishes there, but the moments against
\(1,x,x^2\) force \(P=0\) (shifted moment determinant \(1/43200\)).
The same determinant shows \(\mathbf q\notin\mathcal P_3(\mathbf c)\):
a cubic representative would vanish at zero and have all three
of those moments zero. In fact \(q_2=-c_2^2/2\ne0\).

Equations (2)–(3) show that \(\mathbf r^{\mathsf T}\) kills
\(\mathcal P_4(\mathbf c)\), \(AC^j\mathbf1\) for \(j\le3\),
and \(\mathbf f+C\mathbf d\). Thus
\[
 V\coloneqq\ker\mathbf r^{\mathsf T}
       =\mathcal P_3(\mathbf c)+K\mathbf q
 \tag{6}
\]
over the coefficient field \(K\), and \(V\) is invariant under \(A+C\).
It cannot also be \(C\)-invariant: then \(A|_V\) is nilpotent on
a five-dimensional space, forcing \(A^5\mathbf1=0\), contrary
to the tall condition. In particular
\(M\coloneqq\mathbf r^{\mathsf T}(I-C)\mathbf q\ne0\);
otherwise \(C\mathbf q\) and \(C\mathcal P_3(\mathbf c)\) lie in \(V\).

Let \(t\) be the last index with \(r_t\ne0\) and write
\(\alpha\coloneqq1-c_t\). Triangularity and the invariance give
\(\mathbf r^{\mathsf T}(A+C)=c_t\mathbf r^{\mathsf T}\).
The row \(B_2-\tfrac12B_0(I-C)^2\) kills both
\(\mathcal P_3(\mathbf c)\) and \(\mathbf q\) by (2),
so it is \(\lambda\mathbf r^{\mathsf T}\) for some \(\lambda\).

In the next calculation put \(Y\coloneqq I-C\) and
\(N\coloneqq\mathbf r^{\mathsf T}Y^2\mathbf q\).
The first two equations of (3) give
\(B_0C^k A\mathbf q=-\mathbf r^{\mathsf T}C^k\mathbf q\)
for \(k=1,2\) by substituting (1) and (4).
The same relation at \(k=0\) follows from (2),
so \(B_0Y^2A\mathbf q=-N\).
Since \(B_3\mathbf q=0\) and \(\mathbf r^{\mathsf T}A\mathbf q=M\),
evaluating \(B_2-\tfrac12B_0Y^2=\lambda\mathbf r^{\mathsf T}\)
on \(A\mathbf q\) gives \(N=2\lambda M\).

The singleton in (2) gives \(B_0CAC\mathbf q=0\), so
\(B_0YAC\mathbf q=B_1C\mathbf q=-M\).
But \(B_0YA=B_2-\mathbf r^{\mathsf T}A
=\tfrac12B_0Y^2+(\lambda+\alpha)\mathbf r^{\mathsf T}
 -\mathbf r^{\mathsf T}Y\). On \(C\mathbf q\) this equals
\(N-(\lambda+\alpha+1)M\). Thus \(N=(\lambda+\alpha)M\),
giving \(\lambda=\alpha\).

If \(r_6\ne0\), then \(r_6=-b_6\alpha\) and the sixth entry of
\(B_2-\tfrac12B_0Y^2=\lambda\mathbf r^{\mathsf T}\) gives
\(\lambda=\alpha/2\), a contradiction. Therefore \(r_6=0\) and
\(c_6=1\).

## The remaining clock patterns are impossible

Six distinct clocks are impossible because the first five
coordinates now determine \(\mathbf r^{\mathsf T}\) and
\(\mathcal P_4(\mathbf c)\) separates them. With five distinct
clocks, \(V=\mathcal P_4(\mathbf c)\) is \(C\)-invariant. With
four clocks and one tripled clock, \(C\) acts as a scalar modulo
\(\mathcal P_3(\mathbf c)\), again making \(V\) invariant.

That leaves four distinct clocks with two doubled clocks.
All four aggregate quadrature weights are nonzero. Otherwise
at most three clocks are active; if three are active, they
include at least one endpoint \(\sigma\in\{0,1\}\).
A nonzero \((x-\sigma)P(x)\) of degree at most three would
vanish on the active nodes (also possible if at most two
are active). The same shifted moment determinant excludes
this, reflecting \(x\) if \(\sigma=1\).
Now \(B_0C^i\mathbf q=0\) for \(0\le i\le3\) gives zero
weighted sums on each fiber, so \(\mathbf q\) vanishes at
singleton clocks. The row \(\mathbf r^{\mathsf T}\) kills all
clock functions, hence also vanishes at singletons. It must
read both doubled clocks since \(M\ne0\).

If \(\gamma\) is the other doubled reflected clock, then
\((Y-\alpha I)(Y-\gamma I)\mathbf q=0\).
Applying the residual row shows \(N=(\alpha+\gamma)M\),
contradicting \(N=2\alpha M\) and \(\alpha\ne\gamma\).

Finally, over a nonzero commutative unital ring the cleared
tall condition forces \(6!\) to be a unit, paying all the
denominators above. Reduction to a maximal residue field
preserves the cleared scalar conditions and strict triangularity.
The field proof then rules out six stages. Seven-stage attainment
over every admissible ring remains open; the known interval over \(\mathbb Z[1/30]\) is seven to eight.
