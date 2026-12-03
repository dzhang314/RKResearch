# Width 25: the full \(f_5,f_6,f_7,f_8=(6,7,8,10)\) branch is impossible

Let \(K\) be a field with \(16!\ne0\), and let \(A,b\) be an
original strictly explicit width-25 tableau of ordinary order
sixteen. Grades are rooted size minus one. If the original pure
ranks satisfy
\[
                            (f_5,f_6,f_7,f_8)=(6,7,8,10),
\]
then the tableau is impossible. No hypothesis on \(F_4\), including
its dimension or whether it has a nonzero seed fit, is used.
This is a rank-tuple exclusion, not a new numerical floor.

## 1. Exact original support and individual blind columns

Use the notation \(c=A\mathbf1\), \(C=\operatorname{diag}(c)\),
\(y=1-c\), \(d=2A^T(yb)-y^2b\), and physical origin \(o\) and
last row \(t\). The
[full-eighth lower-middle census](../erk16-width25-full-eighth-lower-middle-census/README.md),
Sections 1–3, earns \(e_t\in E_8\), \(b_t\ne0\), \(c_t=1\),
\(d_t=0\), the actual band \(E_8^\perp=dK[Y]_{\le5}(y)\),
\(F_7\)-nullity at every live original \(d=0\) coordinate, and
the following exact count for this tuple. There are fifteen
physical seed rows, at fifteen distinct labels, four physical
blind rows \(g\ne o,t\) with \(d_g=y_g b_g=0\), five physical
contrast rows at five distinct labels, and the separate
terminal. They account for all twenty-five original rows.
In particular, an origin outside contrast must be a seed row.

More precisely the actual fifth fit is rank two, its kernel
is \(F_5\cap\mathcal H\), and its two generators are the literal
copies \((Q_\ast,P_\ast)\) and \((YQ_\ast,YP_\ast)\), with
\(\deg Q_\ast\le4,\ \deg P_\ast\le3,\ Q_\ast\ne0\). Here
\(\mathcal H\) is the four-dimensional compensated blind
carrier. Its dimension is \(6-2=4\), so the entire \(\mathcal H\)
lies in \(F_5\). The contrast is that of the *same* quartic
generator: \(V=ybQ_\ast(y)-dP_\ast(y)\). Every contrast row
has \(d_i=0\) and \(y_i b_i Q_\ast(y_i)\ne0\). The full band
ensures its physical axis belongs to \(E_8\).

For each original blind \(g\), the compensated vector
\[
                     e_g-(b_g/b_t)e_t\in\mathcal H\subseteq F_5
\]
vanishes at \(t\). This is the genuine \(F_7\)-nullity
there, since \(F_5\subseteq F_7\); alternatively, pair the
vector with the actual \(e_t\in E_8\) in the paid pure output
test. Its value at \(t\) is \(-b_g/b_t\), giving \(b_g=0\).
Thus \(e_g\) itself belongs to \(F_5\), before any advance
is used. Now \(A e_g\in F_6\subseteq F_7\), so at every
original contrast row \(i\) we have
\[
                                  A_{ig}=0 .
\]
This is an individual physical tap identity, not a pooled
cancellation or an assumption of zero blind weights.

## 2. A literal first mark refunds the forward budget

Choose an actual \(w\in F_5\) realizing \((Q_\ast,P_\ast)\)
and let \(q(X)=Q_\ast(1-X)\). Choose \(w_1\in F_5\)
realizing the literal reflected multiplier \((1-Y)\) of
that same pair. On every physical seed coordinate \(Cw\)
and \(w_1\) have identical values. Their difference lies
in \(F_6\) and hence vanishes on every live zero-seed row
and at the original pure origin. Its pure zero mass
therefore puts it in the compensated blind carrier.
Consequently
\[
                             Cw\in F_5,\qquad C^2w\in F_6 .
\]
Equivalently, one may use the unchanged actual fit kernel
at the single sixth advance in the cited census. There is
no claim that \(w\) or \(Cw\) belongs to \(F_4\).

Set \(\theta=q(c)-w\). It vanishes at each seed row and
has value \(q(c_i)\ne0\) at each contrast, where \(w\)
vanishes by the actual \(F_7\)-nullity. It may have values
on blind rows and at the terminal. The blind values
contribute nothing to any contrast read because all the
individual blind taps just proved are zero, and the
terminal is later than every contrast. Thus locally on a
contrast row the only possible predecessors from \(\theta\)
are **strictly earlier physical contrasts**.

For every polynomial \(R\) of degree at most two,
\(R(c)w\in F_6\) by the actual first-mark refund, and
\(\deg(Rq)\le6\). The
[paid forward primitive identity](../erk-native-paid-forward-primitives-and-hermite/README.md)
and the genuine pure unary advance give
\[
  A(R(c)\theta)-J(Rq)(c)
   = A((Rq)(c))-J(Rq)(c)-A(R(c)w)\in F_7,\qquad
                   J(U)(x)=\int_0^x U(X)\,dX .
\]
Its value at each actual contrast is zero. This pays the
full degree-two forward port with a fifth-grade source:
there is no \(F_8\) correction available to conceal a stop.

## 3. The origin and the complete paid scalar contradiction

If the origin is outside contrast then it is a seed row,
so \(q(0)=w_o=0\), by purity at the physical origin.
Write \(q=XL\), with \(L\ne0\) of degree at most three.
All contrast clocks are nonzero in this case, and distinct.
At the first contrast \(u\), strictness kills the forward
input for \(R=1,X,X^2\). At the next contrast \(a\), the
inputs for \(R=X-u,\ X(X-u)\) also vanish, because they
kill the only earlier contrast. Thus the five stopped
primitive equations for \(L\) are exactly the
[paid cubic origin veto](../erk16-paid-physical-weak-ingress/README.md),
Section 4: the three primitives with weight \(X\) at \(u\)
and the two first-clock-masked primitives at \(a\). Both
nonzero and distinct guards are earned from the physical
contrasts. That gate is a contradiction. Hence the
original physical origin is in contrast.

Now the four subsequent contrast clocks \(u,a,h,z\), in
chronology, are all distinct and outside \(\{0,1\}\).
The two actual forward outer stops at \(u\) use \(R=X,X^2\)
to kill the origin; the inner stop at \(a\) uses
\(R=X(X-u)\). The paid reverse port with the *same*
\(Q_\ast,P_\ast,V\), and the actual \(E_8\) band, gives the
two right outer stops at \(z\) and the last-different
inner stop at \(h\), exactly as in Section 3 of the
[original fourth-mask proof](../erk16-paid-reflected-rank-two-fourth-mask/README.md).
The reverse products have their original two costs
\(8+4+1+3=16\) and \(8+3+1+4=16\); forward refund does not
change them. The six global equations are earned by
multipliers \(XZ(X)X^j\), \(0\le j\le5\), where \(Z\)
is the monic hull of the four nonorigin contrast labels
in forward orientation. These have degree at most ten
and annihilate the physical contrast individually.
Their two reflected moment costs are \(4+10+2=16\)
and \(3+10+3=16\).

This is exactly the complete all-paid weak-five scalar
packet identified in that section: low degree at most
two, cubic, and quartic projection, integer hull, and
three exceptional residue fibres. It is inconsistent
over every field with \(16!\ne0\). No use of a nonzero
fourth-grade fit, a copied row, an ordered abscissa,
or any order-seventeen condition is made.
