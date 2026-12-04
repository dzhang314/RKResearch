# Two zero output weights force a visible fourth-grade direction

Consider a real, strictly explicit, 25-stage order-sixteen tableau.
Use the original rooted spaces \(F_j,E_j\) (pure and full, with
grade equal to tree size minus one) and reflected reverse flags
\(L_j\). Assume \(\dim F_8=9\), the first reverse seed vanishes,
\(\dim L_6=7\), and the original quadratic reverse seed
\(\mathbf d\) has three distinct abscissae in its support. Let
\(C=\operatorname{diag}(\mathbf c)\), and let \(U\) be the
three-dimensional span of the signed fibre rows of \(\mathbf d\).
Let \(\mathbf h\) be the cyclic head of the reflected flag, as in
the [three-label cyclic theorem](../erk16-width25-eighth-nine-rank-seven-low-seeds-cyclic/README.md).
Assume exactly two entries of \(\mathbf b\) vanish and
\(\mathbf b\odot(2A\mathbf c-\mathbf c^{\odot2})=0\).

**Claim.** There is a fourth-grade pure column \(\mathbf u\) whose
weighted image has a nonzero constant \(\mathbf h\) component modulo
\(U\). The largest \(C\)-invariant subspace \(V\) of \(F_5\)
has dimension three, and \(F_7+CF_7=V+\operatorname{span}
(\mathbf u,C\mathbf u,\ldots,C^4\mathbf u)\) has rank eight.
This does not exclude the two-zero-weight case.

## Use the one-dimensional clock advance

The [original clock advances](../erk16-width25-eighth-nine-rank-seven-low-seed-physical-count/README.md)
give \(F_5+CF_5=F_6\) and \(F_6+CF_6=F_7\), of dimensions
six and seven, respectively. The proof of the
[paid outgoing gain](../erk16-width25-eighth-nine-three-quadratic-labels-invisible-fourth-ghosts/README.md#1-paid-rank-bounds-for-physically-invariant-pure-subspaces)
at grade five is independent of the weighted quadratic defect.
It gives \(\dim V\le3\). By the one-drop argument in the cyclic
theorem, \(F_5=V+\operatorname{span}(\mathbf v,\ldots,C^{4-k}\mathbf v)\)
where \(k=\dim V\).

The paid weighted images of \(F_5\) lie in
\(U+\mathbf h\operatorname{span}(1,\mathbf c)\), with at least
seven nonzero clock components of \(\mathbf h\) modulo \(U\).
The image of an invariant column in \(V\) must lie in \(U\):
if its head coefficient is an affine polynomial \(P\), then the
coefficient of its second mark is both \(X^2P\) and affine on
these clock components. This forces \(P=0\).
If \(k\le2\), the same argument applies to the cyclic generator
and then all its marks give weighted images in \(U\).
But multiplication by \(\mathbf b\) has a two-dimensional kernel,
so its image on the five-dimensional \(F_5\) would then be exactly
\(U\); both zero-weight coordinate axes would belong to \(F_5\).
Since \(U\) is invariant, every marked column would have a lift
back to \(F_5\) with the same weighted image and difference in
those two axes. This would make \(F_5\) invariant, a contradiction.

Thus \(k=3\) and \(F_5=V+\operatorname{span}(\mathbf v,C\mathbf v)\).
The same weighted argument with the first mark shows that the
head coefficient of \(\mathbf v\) is constant. It is nonzero,
or the invariant-image contradiction would recur. The dimension
increase of \(F_5+CF_5\) also proves \(C^2\mathbf v\notin F_5\).

## A forward projection rules out invisibility at grade four

If the weighted image of \(F_4\) is contained in \(U\),
the independent head coefficients of \(\mathbf v,C\mathbf v\)
force \(F_4\subseteq V\). Paid pure growth gives \(f_3\ge2\)
and \(f_4\ge3\): the quadratic defect is nonzero at the first
nonzero abscissa, so there is nonzero grade-two purity, and the
paid forward growth applies in the next two grades. Consequently
\(F_4=V\) and \(AF_3\subseteq V\).

On each abscissa block choose greedily the first linearly independent
coordinate evaluations on \(V\). Let \(P\) be the projection onto
\(V\) matching those evaluations. Every coordinate evaluation on
\(V\) is a combination of selected evaluations at or before it
in that block. Hence \(P\) is lower triangular and commutes with
\(C\). For \(Q=I-P\), the matrix \(QA\) is strictly lower
triangular. The map \(QA|_V\) kills \(F_3\) and has rank at most
one. Write its coordinate values as \(\xi_i\lambda(\mathbf z)\)
for \(\mathbf z\in V\).

Put \(\mathbf w=P\mathbf c\) and \(\boldsymbol\delta=Q\mathbf c\).
In particular \(\delta_i=0\) at every zero abscissa. Apply \(Q\)
to the first three actual [forward primitive laws](../erk-native-paid-forward-primitives-and-hermite/RKPaidForwardHorizonPrimitives.lean),
whose errors belong to \(F_2,F_3,F_4\subseteq V\).
For \(m=0,1,2\) this gives
\[
 \frac{c_i^{m+1}\delta_i}{m+2}
 =\xi_i\lambda(C^m\mathbf w)+(QAC^m\boldsymbol\delta)_i.
\]
At the first nonzero \(\delta_i\), let \(r=c_i\ne0\).
The three components on the incoming part vanish by strictness,
so the fixed \(\lambda\)-vector is proportional to
\((r/2,r^2/3,r^3/4)\). At a later nonzero \(\delta_i\)
with abscissa \(x\), assuming earlier nonzero entries have clock
\(r\), the incoming vector is proportional to \((1,r,r^2)\).
But the determinant of the rows \((x/2,x^2/3,x^3/4)\),
\((r/2,r^2/3,r^3/4)\), \((1,r,r^2)\) is
\(r^2x(x-r)^2/24\). Hence \(x=r\) by induction. The argument
also covers \(\boldsymbol\delta=0\): in either case there are
at most five abscissae, namely zero, the at most three blocks of
\(V\), and at most one new nonzero clock. Squared nodal
integration, paid by order sixteen, rules this out.

Now take a visible \(\mathbf u\in F_4\). Because
\(C\mathbf u\in F_5\) and \(C^2\mathbf v\notin F_5\), it
is a nonzero multiple of \(\mathbf v\) modulo \(V\).
The rank-seven space and its clock advance give the stated
rank-eight span. This is a structural mathematical argument,
not an unrestricted stage bound or a Lean endpoint.
