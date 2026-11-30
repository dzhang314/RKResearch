# A quadratic numerator cannot rescue the regular 8+12 opening for real DIRK14

This is an exact exclusion for the
[repeated-pair 8+12 chart](../dirk14-twenty-repeated-pair-gates/README.md)
with the usual regular low opening \(0,1,r,1,u,z,\ldots\).
An apparently freer variant would give the weighted \(H\) a
genuine quadratic barycentric numerator. It would pay more scalar
matching, but would require both actual low cubics \(C,R\) to
drop. Here simultaneous drop is impossible over the reals.
This does not exclude the existing affine-numerator moving
chart, reordered low openings, or general 20-stage DIRK14.

Run with SymPy:

    python3 -B replay.py

The script uses exact rational functions in \(r\); there is
no finite sample extrapolation or floating-point root test.

## Why both degree drops would be physically necessary

Keep the actual degree-five old decoder and exact old-copy rows,
the true size-seven \(BP_3\) residual space, and the actual low
reverse reads of the regular chart. In particular the \(Y^5\)
scalar defect is \(2g+hC\) and \(\widehat A(Yh)=hR\);
\(C,R\in P_3\). The local repeated marker \(G\) has zero aggregate.
On ten distinct proper new labels \(K\), suppose \(H=wh\) has
the post-pooling values \(U(Y)/(\gamma B(c)K'(X))\), with
\(\deg U=2\), nonzero leading coefficient. Then \(H\) kills
\(BP_6\) and does **not** kill \(BP_7\) by the literal
barycentric leading-coefficient formula.

In the cumulative true residuals through size eight, \(BP_4\)
is physically present: multiply a size-seven profile by the
clock (attach a leaf), subtract the old-decoder difference
in \(BP_3\), then use the already present \(BP_3\).
The grade-five adjoint identity \(\mathcal D_5 Z=0\)
on these true inputs gives \(HC\perp BP_4\).
Thus \(C_3=[Y^3]C=0\); otherwise a degree-four test with
nonzero leading coefficient reads the nonzero \(BP_7\) moment.

Also test the grade-three adjoint identity on a root
grafted onto each true size-\(\le8\) input and then padded
by a leaf (affine combination for multiplication by \(Y\)).
This is a true size-\(\le10\) input. Its residual differs from
\(Y N Z\) by a polynomial of degree at most seven vanishing
at the three old copies, hence in \(BP_4\). The exact copy
evaluation and integration identities justify this for any
old profile, not only a pure scalar one. Since
\(\mathcal D_3\) is a nonzero scalar multiple of
\((3/2)G+\lambda H\), the polynomial piece is killed.
On \(Y N Z\) the \(G\) part transfers to the paid \(G/2+H\)
because \(Y G=G\); this also kills \(BP_4\).
The nonzero \(\lambda\) then gives \(HR\perp BP_4\).
Thus \(R_3=[Y^3]R=0\) is physically necessary too.
All these adjoint tests follow by the same actual integration
by parts as in the [8+12 proof](../dirk14-twenty-repeated-pair-gates/README.md).
No assumption that every higher residual is pure is used.

## Division-free necessity for the unique \(C_3=0\) clock

Use the literal regular first five physical rows with proper
clocks \(1,r,u\), where
\(D_2=r^2-4r+1\) and \(u=-r(r+1)/D_2\).
The normalized \(h\) at the \(u\) row is exactly
\[
 h_u=-\frac{r^3(r+1)^2(2r-1)(5r^2-14r+5)}
                  {36(r-1)D_2^4}.
\]
Let \(M_4=Y(Y-1)(Y-r)(Y-u)\) and \(p_3\) be the early
representative of \(h+\kappa g\), with the true pooled value
at \(1\). Let \(P,Q\) be the original affine low ratios.
If \(C_3=0\), \(C\) is precisely the quadratic \(C_0\)
through the three first nonzero-\(h\) values. Define
\[
 \begin{split}
 D &=\lambda([Y^2]M_4-Y[Y^3]M_4)
          +P([Y^3]M_4-Y)+C_0,\qquad
 N=Y JM_4-J(YM_4),\\
 A_0&=\lambda[Y^3]M_4+P,\qquad
 L_0=\lambda[Y^3]p_3-Q-\kappa.
 \end{split}
\]
The new \(z\) row on the zero sampled polynomial
\((Y-z)M_4\) necessarily gives \(h_z D(z)=N(z)\).
Its true marked read, using the representative
\(p_3+(h_z-p_3(z))M_4/M_4(z)\), requires at \(z\)
\[
 M_4(Jp_3+h_z L_0)+(h_z-p_3)(JM_4+h_z A_0)=0.
\]
Multiplying by \(D^2\) and substituting \(h_zD=N\)
does **not** divide by \(D\); it proves
\[
 F=M_4(D^2Jp_3+NDL_0)+(N-p_3D)(D JM_4+NA_0)=0.
\]
Over \(\mathbb Q(r)\), put \(P_2=5r^2-14r+5\),
\(B_2=7r^2-19r+7\). The exact replay factors \(F\) as
\[
 \frac{3(r-1)^3D_2^2}{50(r-2)(2r-1)^2P_2}
 M_4^2Y^2(Y-u)^2(Y-z_C),\quad
 z_C=-\frac{2r(r-2)(r+1)(2r-1)B_2}
                 {3(r-1)^2D_2P_2}.
\]
The scale is nonzero under the original regular guards:
\(r\ne0,1\) from the first distinct sites; \(r\ne-1,D_2\ne0\)
from nonzero distinct \(u\); \(r\ne2,2r-1\ne0\) from the
guarded repeated amplitude; \(P_2\ne0\) from \(h_u\ne0\).
Since \(z\) lies off the first hull, \(z=z_C\).
At that clock the scalar slope is
\[
 D(z_C)=2r^2(r-2)^3(r+1)^2(2r-1)^2/[3(r-1)P_2^3]\ne0 ,
\]
so the forced amplitude is \(N(z_C)/D(z_C)\). This also
rules out hidden branches where the scalar slope was zero
before elimination.

## The surviving cubic read is never quadratic

The corresponding degree-four representative is
\(p=p_3+\xi M_4\) with
\(\xi=(1+[Y]Q)/[Y]P=5P_2/[36(r-2)(r-1)^3]\).
Its affine \(V=Q+\kappa-\mathcal T p\) has slope exactly
\(-1\). This is why the tempting low integration identity
relating \(R_3\) to \(C_3\) becomes exceptional here.

Because \(C\) has degree at most two, the true low
\(R_3\) equals the leading coefficient of the degree-three
interpolant of \(J(Yp)/p\) on the four proper sites
\(1,r,u,z_C\). Indeed the quotient target is
\(R+\kappa-\mathcal T(Yp)\), with \(\deg\mathcal T(Yp)\le2\);
the literal identity at each singleton and the pooled one
give the interpolations, just as in the moving fifth gate.
Write \(P_{12}\) for
\[
153r^{12}-1996r^{11}+11474r^{10}-39048r^9+89265r^8
 -145530r^7+171564r^6-145530r^5+89265r^4-39048r^3
 +11474r^2-1996r+153 .
\]
The exact amplitude \(h_z\) has a factor \(P_{12}\) in its
numerator (see replay); hence \(P_{12}\ne0\) by \(h_z\ne0\).
The extracted coefficient is
\[
 R_3=-\frac{3(r-1)^2(r+1)D_2
     (13r^4-74r^3+132r^2-74r+13)^2}
        {10(r-2)(2r-1)P_{12}}.
\]
The inner quartic is strictly positive for real \(r\):
thirteen times it equals
\((13r^2-37r+13)^2+9r^2\), whose summands cannot both
vanish. All other factors are guarded nonzero. This proves
\(R_3\ne0\), independently of any later clock, high amplitude,
or filler choice. No zero-weight stage is silently removed.
