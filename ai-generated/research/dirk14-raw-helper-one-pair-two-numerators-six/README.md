# An actual earlier helper with two independent W10 numerators and one pair

This is a positive exact **six-row reverse prefix**, not
a quadrature attachment or an order-fourteen tableau.
It keeps one genuine repeated numerical pair and an
individually weight-zero helper, but the **helper comes
before the pair returns**:
\[
                   0,\ 1,\ r,\ u,\ w,\ 1 .
\]
The result is outside the two-pair mixed-\(D_2\)
exclusion. Its true \(G\) has just the local trapezoid
axis. The actual adjusted \(D_3\) is not proportional
to \(H\), which changes the required pooled low grade.

## Read budget with one actual pair

The prospective restored fold has eight old and
twelve new physical stages, two old weighted clocks,
one numerical pair, and hence eleven numerical new
labels including origin and helper. With the stated
old scalar pads \(B_2P_7,B_2P_6,B_2P_5\) in grades
\(10,9,8\), cardinal interpolation on eleven labels
allows degrees \(1,2,3\), respectively, in the
origin-zero pooled numerator after removing the common
factor \(X/(B_2\Psi')\). The true \(H\) and the
true adjusted third defect may therefore have
**independent affine numerators**. This is distinct
from the one-dimensional pooled \(W_{10}\) with
two pairs, where the third normalized defect is
one constant times \(H\).

In the replay write \(\mathcal M=N^\top\),
\(X=\eta Y,\ \eta=1/4\);
\[
 H=\mathcal M G/\eta-G/2,\qquad
 J_3=D_3/\eta^4-\tfrac32G.
\]
Use the explicit prospective numerator polynomials
\[
        H_n(Y)=1+Y,\qquad L_n(Y)=4Y+11/8,\qquad
                     J_3=H\,L_n/H_n .
\]
The two affines are genuinely independent.
The identity here is tested against **raw** \(D_3\)
on each physical coordinate, not prescribed only
after pooling. We do not claim that \(H\) matches
a completed signed cardinal rule yet.

## Exact literal prefix and extra independent mark

Take \(r=1/2,\ u=1/6,\ w=3/4\) and signed physical
weights \(1,-2,3,-4,0,-2\) as a local sample.
At positive or negative live weights use the usual
diagonal normalization of the input block.
For the helper raw donor solve use
\[
 d_i=\mathcal M_{wi}b_i/(\eta H_w),\quad dP_2=0,
 \quad d g=1,\quad H_w=1 .
\]
This is a genuine four-donor square on actual earlier
distinct labels \(0,1,r,u\); it never divides by the
helper's zero weight. The scalar third ratio at the
first proper and helper is respectively \(9/4\) and
\(5/2\). Its ratio at \(u\), \(7/4\), picks the true
\(h_u\) by the original causal \(P_2+g\) solve, not by
assigning a stage profile freely.

The true scalar fourth ratio numerator is quadratic,
fitted from the actual first \(r,u,w\) outputs.
For the monic hull \(M=Y(Y-r)(Y-u)(Y-1)\), the
original returned-trap scalar comparison is
\(2JM(1)+h_t\,\mathcal T M(1)=0\).
The duplicate has actual opposite \(g=-1/6\); its
equal nonzero weight is kept separate. Solve its
actual \(P_3+g\) square on the five live coordinates.
The fifth ratio numerator is cubic from the four
true \(r,u,w,1\) comparisons.
The resulting physical dimensionless heights are
\[
                  h_r=-1/144,\quad
       h_u=5/11664,\quad h_t=-20/27 .
\]

A free raw helper-to-return coefficient changes the
direct incoming \(H,J_3\) outputs in the same ratio
\(L_n(w)/H_n(w)\). It cannot pay the independent
quadratic numerator of \(\mathcal M(J_3-\ell_w H)\),
where \(\ell_w=L_n(w)/H_n(w)=5/2\).
Indeed the input \(J_3-\ell_w H\) has helper value
exactly zero, even if its true raw self is nonzero.
The exact arithmetic confirms this independent
condition before fixing the tap. The scalar shadow
there is the true effective height proportional to
\((Y-w)h/H_n\) on \(r,u,1\), using the actual pooled
trap height \(h_t/2\). It is \(-1/6\) times the
three values of
\[
                p=Y(28Y^2-21Y+3)/36.
\]
The replay verifies the actual primitive identity
\(Jp-(7/20-Y/5)p=(7/20)M\), which explains the affine
ratio needed for this extra true direct mark.

Choose the normalized relative helper-to-return tap
\(1/3\), giving actual raw entry \(-1/6\).
The true helper self then has normalized value
\(-47/400\), actual raw \(-47/1600\), from its first
incoming \(H\) requirement. Both are strictly
nonzero. The script checks the literal lower
triangle, raw \(G\)-to-\(H\) and adjusted \(D_3\)
binding, all 36 \(D_0,\ldots,D_5\) output entries,
and all 24 direct and \(Y-w\) shifted incoming
entries for \(H,J_3\). Direct numerators are at most
quadratic and shifted numerators at most cubic.
This is a six-row finite witness only; an actual
seventh, scalar attachment, remaining signed weighted
conditions and forward restores are separate.

Requires Python 3 and SymPy; no source imports.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 python3 -B replay.py | diff -u expected.txt -
