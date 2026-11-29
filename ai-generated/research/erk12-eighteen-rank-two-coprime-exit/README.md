# Exact coprime exit for the large rank-two ERK12 head

**Result.** A strict real width-eighteen ordinary order-twelve
tableau with all output weights nonzero cannot lie in the
surviving \(r=2,f_4=4,N=10\) chart of the
[fibre packing](../erk12-eighteen-rank-two-fibre-packing/README.md).
This is the entire coprime \(D,q\) case, including the two allowed
three-row latent geometries. No restriction is put on the sign
of any output weight, or on the range of physical clocks.
The same fixed rigidity excludes the separate all-live \(r=3\)
two-pair chart with \(D,q\) coprime. This packet does not cover
any common-root chart.

Write \(D=L_6'/42=132X^5-330X^4+300X^3-120X^2+20X-1\),
and \(\xi_1<\dots<\xi_5\) for its five simple interior roots.
As before \(U\) is the three-dimensional invariant pure
\(C\)-core, with genuine
\[
        F_4=U+\mathbb Rw,\qquad F_5=U+wP_1,\qquad F_6=U+wP_2 .
\]
The literal endpoints \(i=1,18\) have clocks 0 and 1; \(U,w\)
vanish at the endpoints. The endpoint relation is
\(D(c)=e_{18}-e_1+u_f+wq(c)\), \(q\ne0,\deg q\le1\);
throughout this packet \(D,q\) are coprime.

## 1. Genuine grade-five causal flags, including latent peers

The fully cleared branch has three-dimensional core on six
physical rows, with all head cleared there and their indicators
in \(U\) blockwise, including the two-dimensional active block
if not separately ruled out. Its ten other nonendpoint rows
are ten distinct effective exterior labels with \(D=wq\).
If there is a latent three-slot fibre instead, two genuine active
indicators on four rows clear the active core. Among the other
nonendpoint rows there are nine distinct ordinary exterior
singletons and one latent exterior label \(\eta\) with three
physical peers, as in the packing. There are two coprime options:

* At \(q(\eta)\ne0\) the head has been gauged to the same
  \(D(\eta)/q(\eta)\) at its three peers, and the localized genuine
  direction \(u\in U\) has three distinct nonzero amplitudes there.
  Indeed \(bu=bu^2=0\) and all \(b_i\ne0\) make an unequal-amplitude
  singleton impossible if there are only two amplitude values.
  A common nonzero amplitude of all three would contradict the
  nonzero ordinary pool of this fibre, from the exact packing.
* At \(q(\eta)=0,D(\eta)\ne0\), the localized direction is the
  **whole indicator** of the three peers in the exterior set.
  Its ordinary and first head pools both vanish, the latter by
  the true product with \(w\). The head is not constant there,
  and its three reads are distinct: two distinct values would
  instead make each head-amplitude pool zero by the two moments,
  contradicting the individual nonzero weight of one of the peers.
  A zero head read at one peer is allowed.

All normal exterior labels have \(q\ne0\) and \(D=wq\).
They are disjoint from the five roots of \(D\), as is the latent
label by the signed-moment packing in these cases. Core or
literal endpoint rows at any of these same numerical clocks
are not silently counted or removed.

Order the ten exterior labels \(x_1,\dots,x_{10}\) by their
physical **reveal**: the row itself for a singleton, the second
physical peer for the possible latent label. The following tests
are on the original full tableau, not a trimmed or reordered one.

For any polynomial \(\Pi\) of degree at most six there is a unique
representation
\[
          \Pi=q f+D v,\qquad f(0)=0,\quad \deg f\le5,\quad\deg v\le1 .
\]
The linear map has seven dimensions on each side and zero kernel:
\(D\mid f\) in the kernel, whence \(f=0\) by the anchor and
\(D(0)\ne0\). The actual grade-five input is \(f(c)+wv(c)\),
with its active-core reads cleared by \(U\). In the fully cleared
case, clear every core block, which is possible as its head is
zero there and all its block indicators are genuine. Its physical
origin read is already zero; its terminal read never contributes
to a nonterminal advance.

At an ordinary exterior label the input reads \(\Pi(x)/q(x)\).
At a uniform-head latent label, it reads that same constant at
all peers before a freely chosen correction by \(u\). At a
foreign latent label \(q(\eta)=0\), it instead reads
\(f(\eta)+w_i v(\eta)\); its transformed scalar label read
\(\Pi(\eta)=D(\eta)v(\eta)\) represents precisely the head
coefficient modulo its genuine constant indicator.

Suppose \(\Pi\) vanishes at the first \(m\) reveal labels, and
let \(i_*\) be the physical reveal of the next label. If the latent
label is in the prefix, its read can be cleared at **all** its
peers (its uniform part is already zero in the first case,
or \(v(\eta)=0\) in the foreign case). Otherwise at most one latent
peer is strictly before \(i_*\). Subtract a multiple of the actual
localized \(u\) to clear that sole predecessor if it exists:
it has nonzero \(u\) in the uniform case and \(u=1\) in the
foreign case. Every other physical predecessor is now zero.
Strictness gives zero on every physical output row through \(i_*\).
All input corrections were actual \(F_4\subset F_5\) members,
even with interleaved core or extra same-clock peers.

The genuine grade-six advance has model \(Jf=\int_0^X f\)
and pure part in \(U+wP_2\). Away from the latent label its
normal transformed reads are given by the one polynomial
\[
                       \Pi^+=q Jf+D v_2,\qquad\deg\Pi^+\le7.
\]
At the latent label, the two zero physical output reads at
or before its reveal imply the zero of \(\Pi^+\) as well
whenever they are both paid by the cut. In the uniform case they
have a common scalar part \(Jf+w v_2\) plus a multiple of the
two distinct \(u\) reads; in the foreign case they have a common
part plus \(v_2(\eta)\) times two distinct head reads. This
explains exactly why a single first peer is not used as its reveal.
Consequently \(\Pi^+\) vanishes at all first \(m+1\) reveal labels.

On the five fixed \(\xi\) nodes, let \(\mathcal J\) send a vector of
values to the integral from zero of its degree-five interpolant
anchored at zero. It is invertible: a primitive of degree at most
six has a double origin zero, and cannot also have the five
distinct nonzero \(\xi\) zeros unless it vanishes. Put
\(H_m=\prod_{j\le m}(X-x_j)\), \(z_m=H_m/q\) **as virtual node
values**. With \(P_k\) evaluated on those nodes, the preceding
actual causal tests show
\[
 \mathcal J(z_m P_{6-m})
     = (X-x_{m+1}) z_m P_{6-m}\qquad(m=4,5).
\]
Indeed take \(\Pi=H_m p\), \(\deg p\le6-m\). Its output polynomial
is divisible by \(H_{m+1}\) with quotient of degree at most \(6-m\).
On the fixed nodes, \(\Pi^+/q=\mathcal J(\Pi/q)\).
This gives inclusion first; the two spaces have the same
dimension \(7-m\), by invertibility and all nonzero virtual
values of \(z_m,X-x_{m+1}\). These equalities use no assertions
about higher-than-grade-six pure spaces.

## 2. A five-node invariant-subspace rigidity lemma

Let \(C\) act by multiplication by \(X\) on the five fixed nodes,
and \(H=\mathcal J^{-1}\). We prove: if \(a\) avoids these nodes,
\(z\) is pointwise nonzero there, \(k=1\) or \(2\), and
\(K=H(C-aI)\) preserves \(zP_k\), then exactly the following
types are possible:
\[
 \begin{array}{lll}
  a=0, & z\text{ is proportional to }X^j, & 1\le j\le4;\\
  a=1, & z\text{ is proportional to }X^2D'/(X-1)^d, & 0\le d\le k+1 .
 \end{array}
\]
Only necessity is asserted.

For node values \(v\), let \(U_v\) be the unique polynomial of
degree at most four with values \(v/X^2\). The inverse integral is
\(Hv=(X^2U_v)'\) at the five nodes. Put
\(\ell(v)=[X^4]U_v/132\) and \(u=X^2D'\) on the nodes.
Since \(U_{Cv}=XU_v-\ell(v)D\), differentiation gives
\[
                      [H,C]=I-u\ell,\qquad
       [K,C]=(C-aI)-u\,\ell(C-aI).
\]
For \(0\le j<k\), set \(\mu_j=\ell((C-aI)X^j z)\).

**Zero read case.** If all \(\mu_j=0\), repeated use of the
commutator gives
\(K(X^jz)=X^jKz+j(X-a)X^{j-1}z\) for \(1\le j\le k\).
As \(Kz/z\) has degree at most \(k\), the case \(j=k\) makes it
constant: otherwise the first term has degree \(>k\) and at most
\(2k<5\), so cannot cancel or alias the second term. Write
\(Kz=A_0z\) with \(A_0\ne0\), since \(K\) is invertible.
Let \(U=U_z\) and \(g=U_{(C-aI)z}=(X-a)U-tD\), where \(t\)
is the leading degree-five removal. The zero read \(\mu_0=0\)
gives \(\deg g\le3\). The node identity
\(2g+Xg'=A_0 XU\) becomes the exact polynomial identity
\[
                   (2-A_0)g+Xg'=A_0aU.
\]
In fact the difference of the former two sides vanishes on \(D\);
its only possible degree-five term is \(-A_0tD\), and this
coefficient fixes the multiple. If \(\deg U=4\), the last
identity immediately forces \(a=0\). Otherwise \(t=0\) and
\(g=(X-a)U\). If \(a\ne0\), comparing the lowest nonzero power
\(X^e\) of \(U\) in \(2g+Xg'=A_0 XU\) gives the nonzero factor
\(-a(2+e)\) on the left and zero on the right, impossible.
Thus \(a=0\), and the displayed identity makes \(g\) a monomial
of degree at most three. On the nodes \(z=Xg\), of the asserted form.

**Nonzero read case.** If some \(\mu_j\ne0\), the commutator
and invariance show \(R=u/z\) is represented by a polynomial
of degree at most \(k+1\): divide the commutator on \(X^j z\)
by \(z\), and isolate \(\mu_j u/z\) among terms of degree at most
\(k+1\). The polynomial \(R\) is nonzero at all five nodes.
For \(f\in P_k\), let \(U_f=U_{zf}\), so its values are
\(f D'/R\), and write
\[
               R U_f=fD'+D S_f,\qquad \deg S_f\le k .
\]
This is exact polynomial division. Put \(t_f=[X^4]U_f/132\);
then \(U_{(C-aI)zf}=(X-a)U_f-t_fD\).
Differentiate the exact identity for \(R U_f\) at the nodes,
and use the fixed Jacobi identity
\[
 X(1-X)D''+(2-4X)D'+40D=0,\qquad
 \frac{D''(\xi)}{D'(\xi)}
             =-\frac2{\xi}+\frac2{1-\xi}.
\]
This gives the node formula
\[
 \frac{K(z f)}z
   =(X-a)f'+f
      +(X-a)\left(\frac2{1-X}-\frac{R'}R\right)f
      +(X-a)S_f-t_fR .
\]
The last two terms together have degree at most \(k\).
Their only possible top coefficient cancels, since the degree
\(k+5\) term in \(R U_f=fD'+D S_f\) comes only from \(R U_f\).
Thus the diagonal multiplier
\(G=(X-a)(2/(1-X)-R'/R)\) preserves \(P_k\) on the five nodes.
Such a multiplier is constant: test \(1\) to place it in \(P_k\);
if its degree is \(e>0\), test \(X^{k-e+1}\) to give an actual
degree \(k+1<5\), incompatible with \(P_k\).

Write \(G=\lambda\). Clearing the nonzero denominators at the
five nodes gives a polynomial of degree at most \(k+2\le4\);
hence the node equation is an actual polynomial identity:
\[
      (X-a)\big(2R-(1-X)R'\big)=\lambda(1-X)R .
\]
Equivalently \(-(X-a)F'=\lambda F\) for \(F=(1-X)^2R\).
Since \(F\) has at least a double root at 1, the order of that
root forces \(a=1\). In powers of \(X-1\) the differential equation
then makes \(F\) a single monomial, hence \(R\) is a scalar times
\((X-1)^d\) with the stated degree bound. This proves the lemma.

## 3. Contradiction at the two successive physical reveal clocks

Invert the two causal flags: \(H(C-x_{m+1}I)\) preserves
\(z_m P_{6-m}\) for \(m=4,5\). The rigidity lemma forces \(x_5\)
and \(x_6\) each to be 0 or 1. They are distinct actual exterior
labels, so their orders are either \(0,1\) or \(1,0\).
The exact relation \(z_5=(X-x_5)z_4\) holds at all five nodes.
If \(x_5=0,x_6=1\), one side is an anchored monomial and the other
a nonzero multiple of \(X^2D'/(X-1)^d\). If \(x_5=1,x_6=0\),
the first profile is a multiple of \(X^2D'/(X-1)^d\),
which after multiplication by \(X-1\) has to equal a monomial.
In either case this is impossible over the reals: all \(X\)
values are strictly between 0 and 1, whereas the signs of \(D'\)
alternate at the five increasing simple roots of \(D\).
No agreement between physical order and real numerical order was used.

There is also a characteristic-zero endpoint check of this final
step, if the ingress flags are given after splitting \(D\). In the
order \(0,1\) the equality would make \(D'\) proportional on the
model nodes to \(X^{j-1}(X-1)^d\), of degree at most five. Degrees
less than four are impossible by comparison. In degree four the
polynomials would coincide up to scale, but the monomial product
vanishes at an endpoint and \(D'(0)=D'(1)=20\). In degree five
both exponents are positive, so the difference is a multiple of
\(D\), impossible by evaluating at 0 and 1: the product vanishes
at both while \(D(0)=-D(1)=-1\) and the derivative endpoint values
are equal and nonzero. In the order \(1,0\) the exponents are
\(j-2,d-1\), both between \(-1\) and \(2\). Nonnegative
exponents are treated by the same degree-four comparison. If an
exponent is \(-1\), multiply by its corresponding \(X\) or \(X-1\).
The residual powers on the product side have degree at most two.
The degree-four coefficients of the residues modulo \(D\) of
\(XD', (X-1)D', X(X-1)D'\) are respectively \(330,-330,-105\),
so every comparison still fails. This does not widen the real
all-live ingress or the real packing theorems.

## 4. Coprime two-pair \(r=3\) corollary

The separate [two literal pair chart](../erk12-eighteen-two-pair-middle-geometry/README.md#3-two-exact-causal-flags-in-the-coprime-branch)
with \(D,q\) coprime provides the same forward virtual operator
\(\mathcal J\) and the causal flags with exponent \(7-m\) instead
of \(6-m\), on twelve distinct actual middle rows.
Take its already paid flags at \(m=5,6\).
Their exponents are again two and one, and the two successive
physical clocks are \(x_6,x_7\), which are distinct and avoid the
fixed roots. The same rigidity and either comparison in §3 apply,
for both possible original quadratic dirty patterns. No new
assumption is made about weighted reverse ranks or about the
matrices on any non-coprime branch.

The accompanying independent Python and stock Init Lean verify
the fixed differential coefficient identity, anchored commutator
and endpoint comparison coefficients, not the tableau transfer or
the general rigidity argument.
