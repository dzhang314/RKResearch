# Eleven strict rows with a true dense-six decoder and three physical contacts

We construct **four exact real, strict, eleven-row forward banks**
with a degree-five decoder that is true on every original rooted
input through size six. Each bank has three distinct physical
contacts: evaluation is the corresponding coordinate, and the
decoded integral is literally that physical incoming row, on
arbitrary input. The two positive-contact choices have a common
rescaling with all three contacts in \([0,1)\). This is a forward
construction, not an ordinary order-twelve method or a new stage
bound.

## 1. Two common primitive zeros and a second chronological reader

Start with the
[projected nine-row construction](../erk12-f9-two-independent-sixth-means)
from the variable dense-five bank, normalized so that the original
eight-row horizon is one. The original unscaled horizon is
\(\Theta\); retain its source pivots, \(\Theta\ne0,2\), and
\(v\ne0,2\). Use
\[
 a=v/\Theta,\qquad b=2/\Theta,\qquad
 v=\Theta(12\Theta^2-45\Theta+40)/(15(\Theta-2)^2),\qquad
 \omega=v^3(3v^2-15v+20)/16.
\]
Write \(Jp(X)=\int_0^X p\) and
\(\Lambda(p)=p(a)-\omega p(b)\). With
\[
 Q_0=X^2(X-1)^2,\quad g_j=(Q_0X^j)',\quad
 L_j=\Lambda(g_j),\quad \sigma=L_1/L_0,\quad U=g_1-\sigma g_0,
\]
the actual ninth row is the original decoder's integral at
\(\sigma\). The projected decoder \(D_9\) adds
\(U/U(\sigma)\) times the ninth-coordinate evaluation correction.
Assume \(L_0\ne0\) and \(\sigma\notin\{0,1\}\).
The construction at arbitrary guarded \(\Theta\) has true size-six
discrepancies of rank two in \(X(X-1)(X-\sigma)\mathcal P_2\).

For an explicit basis put
\[
 \begin{split}
 c_0&=\Lambda(X(X-1))/L_0,\qquad d_0=L_2/L_0,\\
 A_0&=X(X-1)-c_0g_0,\qquad B_0=g_2-d_0g_0,\\
 \alpha&=A_0(\sigma)/U(\sigma),\qquad
 \beta=B_0(\sigma)/U(\sigma),\\
 h_A&=A_0-\alpha U,\qquad h_B=B_0-\beta U .
 \end{split}
\]
These are in the actual projected source space. They are
independent when \(L_1^2-L_0L_2\ne0\): \(A_0\) has nonzero
mean at one while \(B_0\) has zero mean at one and nonzero mean
at \(\sigma\); \(U\) has zero means at both. Their primitives are
\[
 \begin{split}
 Jh_A&=X^2 A(X),& A(X)&=X/3-1/2-(X-1)^2(c_0+\alpha(X-\sigma)),\\
 Jh_B&=Q_0 B(X),& B(X)&=X^2-d_0-\beta(X-\sigma).
 \end{split}
\]
Consequently a new \(x\notin\{0,1,\sigma\}\) is a true common
primitive zero exactly when \(A(x)=B(x)=0\).

The checker forms the exact resultant over \(\mathbb Q(\Theta)\).
Its numerator, up to a nonzero rational scalar, is
\((12\Theta^2-45\Theta+40)^4\) times one square-free degree-56
factor. The quadratic factor is excluded by \(v\ne0\).
The degree-56 factor has exactly two real roots,
one in \((1.848,1.849)\) and one in \((2.075,2.076)\);
the checker refines both using exact rational root isolation.
On both intervals the affine coefficient of the remainder
\(A\bmod B=r_0+r_1X\) is nonzero. The identity
\(\operatorname{Res}(A,B)=r_0^2-B_1r_0r_1+B_0^{\mathrm{coef}}r_1^2\),
where \(B_1,B_0^{\mathrm{coef}}\) are the linear and constant
coefficients of the monic quadratic, proves that the real number
\(x=-r_0/r_1\) is exactly a common zero. No small-residual inference
is used.

Take \(h=h_B(x)h_A-h_A(x)h_B\), a nonzero element of the actual
size-six space. Its primitive has the exact factor
\(X^2(X-x)^2\): it has the origin double zero, and both \(Jh(x)\)
and \(h(x)\) are zero. The remaining factor is quadratic and
has strictly positive discriminant at both real \(\Theta\)'s.
Either quadratic root \(y\) is distinct from \(0,1,\sigma,x\)
and gives an invertible two-by-two evaluation matrix on
\((h_A,h_B)\) at \((x,y)\). These are strict outward checks,
including all original source denominators and bank pivots.
The two choices with nonzero contacts of the same sign are
approximately \((x,y)=(2.534992,1.906616)\) and
\((1.184414,0.886125)\); the other choices have \(y<0\).
The exact definitions are the polynomial isolators, affine
remainder ratio and signed quadratic formula in the checker.

## 2. Literal rows and dense-six equality

Choose the basis \(p_x,p_y\) of the true size-six discrepancy
space with evaluations \((1,0),(0,1)\) at \((x,y)\).
The common zero gives \(I_xp_x=I_xp_y=0\).
Since \(p_y\) is a nonzero multiple of the just-constructed
\(h\), \(I_yp_y=0\) as well.

Append these two **strict physical rows**:
\[
  A_{10}=I_xD_9,\qquad
  A_{11}=I_yD_9+(I_yp_x)(e_{10}^{\mathsf T}-\mathrm{ev}_xD_9),
\]
where shorter rows are zero-padded as required and
\(I_zp=\int_0^z p\). Define
\[
 D_{11}=D_9+
       p_x(e_{10}^{\mathsf T}-\mathrm{ev}_xD_9)+
       p_y(e_{11}^{\mathsf T}-\mathrm{ev}_yD_9).
\]
All terms on these lines are defined on arbitrary physical
columns with the indicated padding. Both new rows are true
integrators on every original tree through size six.
For size at most five \(D_9\) is already true, and the tenth
coordinate is its true evaluation, so the added term in row
eleven is zero. For size six the tenth coordinate is the
true evaluation because its integral kills the whole discrepancy
space. The correction then adds exactly \(I_yp_x\) times the
missing value at \(x\); the missing \(p_y\) component has zero
integral at \(y\). This proves the true integrator assertions
for every input, including the non-bush trees. Thus both new
rows evaluate the true derivative through size seven.

Now for every size-six input its original discrepancy is
exactly the linear combination of \(p_x,p_y\) specified by
the newly read errors at \(x,y\), so \(D_{11}\) is dense through
six. Through five both corrections are zero. At \(0,x,y\)
the new decoder's evaluation is exactly the literal coordinate,
and the same three integral identities give its literal incoming
row. At the old contacts \(1,\sigma\) **only** evaluation
is preserved, not the primitive. They are not claimed as
additional folds. The construction uses 11 distinct strict
physical rows at all four choices.

## 3. True eligible source spans and independent replays

Define the source of any rooted tree to be its exact nominal
derivative polynomial minus \(D_{11}\) of its physical
forward stage vector. For an eligible bottom tree of size \(n\)
(all immediate children of size at most six), the source
vanishes at \(0,x,y\): the decoder evaluation and each small
child primitive are literal there. Its degree is at most
\(n-1\) for \(n\ge7\).

On all four heads, the exact cumulative eligible source span
through size \(n\) is
\[
      X(X-x)(X-y)\mathcal P_{n-4},\qquad n=7,\ldots,11 .
\]
The upper bound was just proved. For the matching lower bound,
each of two independently coded original-tree enumerations
builds the nine-row base and the two added chronological rows,
divides the true bottom sources by the three known contact
factors, and certifies nonzero pivot minors by outward interval
arithmetic. The eligible layer counts are \(48,67,123,222,415\),
with cumulative ranks \(4,5,6,7,8\). They also independently
certify full physical input rank 11 through size six, and
audit all 37 dense inputs, 85 actual through-seven contact
reads, and 163 true unary contact identities. Nonzero
minor intervals certify precise rank lower bounds; intervals
containing zero on the displayed exact identities are only
corroboration of their algebraic proofs.

With Python 3, SymPy and python-flint, run:

    sha256sum -c MANIFEST.sha256
    python3 -B model.py | cmp - model.log
    python3 -B profiles.py | cmp - profiles.log

Set \(\texttt{RK_RESEARCH_DIR}\) to the canonical research directory
when replaying elsewhere. The original opening is SHA-256 pinned.
No Lean or ordinary order claim is made.
