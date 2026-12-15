# The affine clean trace at a fourth explicit read

Let \(A\) be strictly lower triangular over a characteristic-zero
field \(k\), with \(c=A\mathbf1\), \(C=\operatorname{diag}(c)\), and
literal first physical row the origin. Use rooted grade (tree size
minus one), scalar primitive \(J\) from zero, and genuine spaces
\(E_j,F_j\) with the model and pure-defect rules through grade five.
In particular pure columns have zero first read. A physical clean
read means a coordinate killing the specified pure space \(U\).

## The three-read bridge

Let \(U\subset F_4\), \(w\in F_4\), and suppose the fifth trace at the
selected clean reads is contained in \(wP_1(c)\). Let \(x,y,z\) be
distinct nonzero clean clocks in physical order. Before \(z\) suppose
every physical row except the origin and the two designated clean
reads \(x,y\) can be cleared by \(U\): its restriction to that set
of coordinates is onto. Alternatively, for this bridge alone, exact
clock-evaluation detectors killing \(U\) suffice if every genuine
grade-four input whose reads at the origin, \(x,y\) are zero admits
a \(U\)-correction making its advance read zero at \(x,y,z\).
No affine marker or coprimality is used.

Put \(H_3=X(X-x)(X-y)\). Correct the genuine grade-four inputs
\(H_3,XH_3\) by \(U\) and advance; their scalar primitives
\(\Phi=JH_3,\ \Psi=J(XH_3)\) have traces in \(wP_1\). The \(x,y\)
minor is \(x^3y^3(x-y)^3/120\ne0\), so \(w_x,w_y\ne0\).
Take pairs \((f,h)\in P_4\times k\) satisfying
\[
 f(0)=0,\qquad f(x)+hw_x=f(y)+hw_y=0 .
\]
This room has dimension at least three and projects injectively to
\(f\), since \(w_x\ne0\). The genuine corrected input
\(Z_4=f(c)+hw+u_4\), \(u_4\in U\), has zero advance at the three
detectors (physically, it vanishes before \(z\)). Thus the trace
of \(Jf\) is in a plane on \(x,y,z\). A nonzero kernel model,
rescaled, satisfies
\[
 Jf=X^2(X-x)(X-y)(X-z),\qquad
 x^2w_y(x-z)+y^2w_x(y-z)=0.                                  \tag{1}
\]
The latter identity is obtained by differentiating the product
at \(x,y\) and using the two actual input zeros. This construction
does not require division by a terminal marker.

Write \(\Delta_{s,z}\) for the \(s,z\) minor of \((\Phi,\Psi)\).
Their affine trace and (1) give
\(x^2(z-x)^2\Delta_{y,z}+y^2(z-y)^2\Delta_{x,z}=0\), even if
\(w_z=0\). Direct substitution of the two primitives factors its
left hand side as
\[
 -\frac{x^2y^2z^2(x-z)^2(y-z)^2}{60}
       \left((x^2-4xy+y^2)z+xy(x+y)\right).
\]
Hence \(z=-xy(x+y)/D,\ D=x^2-4xy+y^2\ne0\): \(D=0\) would
give \(x+y=0\) and then \(D=6x^2\ne0\).

## The fourth read

Here \(x,y,z,q\) are physical clean rows at distinct nonzero
clocks, with \(q\) immediately after \(z\). On **all four** rows
assume \(F_4\) has trace in \(kw\) and \(F_5\) in \(wP_1(c)\).
Let \(I\) consist of all physical predecessors of \(q\) except
row 1 and the rows at \(x,y,z\). Assume \(U|_I\) is onto and the
genuine \(F_3\subset U\) has restriction of codimension at most
one on \(I\). Virtual detectors alone do not give this step.

Put \(H=X(X-x)\). Any \(f\in HP_1\) fitting \(F_3|_I\) can be
cleared by \(F_3\); its advance is zero at \(x,y\), so \(Jf\) there
is in the line \(w\). For \(f=H(X-s)\) the line test, using (1),
is
\[
 (x-z)\bigl(3y^2-4xy+s(6x-4y)\bigr)+x(y-z)(2s-x)
   =6x(x-y)^3(s-y)/D.
\]
Thus the line test has precisely the kernel spanned by \(H_3\).
The fitting space in \(HP_1\) has dimension at least one, so
\(H_3\) fits. Let \(Z_3\in E_3\) be \(H_3(c)\) corrected by
\(F_3\) on \(I\); it is zero before \(z\) and has value \(H_3(z)\ne0\)
there. Therefore \(A^2 Z_3\) vanishes through \(q\), and
\(J^2 H_3\) is in the clean affine fifth trace. The genuine corrected
grade-four input \(H_3(X-z)\) vanishes before \(q\), so its
primitive lies in the same trace. Their sum is \((X-z)JH_3\).

The grade-four defect \(AZ_3-JH_3(c)\) has clean trace
\(-\kappa w\) for a single \(\kappa\). Its advance is zero at both
\(x,y\), so \(JH_3(s)=\kappa w_s\) at those two clocks. As
\(w_x,w_y\ne0\), these two reads fix the affine multiplier of
\((X-z)JH_3\) to \(\kappa(X-z)\), without any condition on \(w_z\).
At \(q\) this gives \(JH_3(q)=\kappa w_q\), so \((AZ_3)_q=0\).
The only possible physical source is \(z\), and \(H_3(z)\ne0\);
thus \(A_{q,z}=0\).

But the true fifth defect of \(Z_4\) from (1) vanishes at \(x,y\),
so its affine clean multiplier is identically zero. Consequently
\((AZ_4)_q=q^2(q-x)(q-y)(q-z)\ne0\), again with \(z\) the only
possible physical source. This contradiction excludes the four
reads outright. It needs no marker or exceptional scalar bank.

## Causal leading-coordinate detectors

The same fourth-read contradiction holds with virtual evaluations that
have consecutive **physical pivots**. Precisely, take four distinct
nonzero clocks \(x,y,z,q\) with increasing physical indices \(j_s\)
and \(j_q=j_z+1\). For each \(s\), use a row \(\ell_s\) supported
only on clock \(s\) at physical indices at most \(j_s\), normalized
by \(\ell_s\mathbf1=1\), with \(\ell_s U=0\) and
\(\ell_s(e_{j_s})\ne0\). Use the literal first physical coordinate
at the origin. Let \(I\) be the physical predecessors of \(j_q\)
except row 1 and \(j_x,j_y,j_z\). Require the same surjection
\(U|_I\) and codimension at most one of \(F_3|_I\), with
\(F_3\subseteq U\). On **all four** detectors require traces of
\(F_4,F_5\) in \(kw_s,w_sP_1(s)\), respectively, where
\(w_s=\ell_s w\).

Beyond scalar polynomial evaluation, clock-local support is used
to give \(\ell_s(Cw)=s\ell_s(w)\). If the intended earlier detector
reads of an input are zero, clear its \(I\)-coordinates by a genuine
\(U\)-correction, or by \(F_3\) when fitting its restriction.
Induction on the physical indices strictly before the receiving pivot
then clears every actual input there: at an earlier pivot, all prior
entries vanish, while its detector equation has a nonzero coefficient
on that pivot. Thus the three-read bridge and the cubic fitting
argument apply with actual strict-prefix zeros. Both corrected
\(Z_3,Z_4\) vanish before \(j_z\), and
\(\ell_z Z_3=H_3(z)\ne0\) gives \((Z_3)_{j_z}\ne0\).

The double advance of \(Z_3\) is zero through \(j_q\), as before;
the affine comparison is unchanged. At the final read **both** true
advances are zero through \(j_z\), so
\[
 \ell_q(AZ_i)=\ell_q(e_{j_q})\,A_{j_q,j_z}(Z_i)_{j_z},
 \qquad i=3,4.
\]
The same zero and nonzero conclusions give the contradiction.
This proof does not assign a stage to an arbitrary virtual reading
or assume triangularity of any projected matrix.

### A single passive intervening pivot

The same calculation allows one physical row \(j_e\) between \(j_z\)
and the next detector \(j_r\), if its leading-coordinate detector
\(\ell_e\) kills the genuine \(E_5\). Both inputs \(Z_i\)
vanish before \(j_z\), and \(\ell_e Z_i=\ell_e(AZ_i)=0\) for
\(i=3,4\). Consequently
\[
 (Z_i)_{j_e}=-\frac{\ell_e(e_{j_z})}{\ell_e(e_{j_e})}(Z_i)_{j_z},
 \qquad (AZ_i)_{j_e}=0 .
\]
The final detector therefore reads both true advances as the
same factor times \((Z_i)_{j_z}\), using the effective source
coefficient \(A_{j_r,j_z}-A_{j_r,j_e}\ell_e(e_{j_z})/\ell_e(e_{j_e})\).
Also \(A^2 Z_3\) is physically zero through \(j_r\).
This is an identity on actual physical advances, including when
the next detector kills scalar models rather than evaluating them.

The [affine ERK12 invariant-third chart](ERK12-ZERO-DEBUT-PIVOTS.md) uses this
calculation when one of its prefix pivots is passive.
