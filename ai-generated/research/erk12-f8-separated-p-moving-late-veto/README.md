# The certified moving fifth mesh fails all six late H contacts of the guarded canonical F8 family

This is a fixed exact-mesh result about the
[genuine moving separated-p fifth root](../erk12-f8-separated-p-moving-fifth-root),
not an exclusion of movable \(s,t\),
or general real 20-stage ERK.
Keep the true seven-old, rank-six pure-cubic
interleaved \(p_1,s,p_2,t\)-first architecture,
literal interpolation and all five actual
folds. The next two effective labels are
the certified \(v,u\).
This proof allows any of the remaining
three live labels to be the final or
penultimate effective reverse label and
keeps all later old \(r\) placements
consistent with those earlier labels.
It is uniform over the **guarded
canonical** dense-five F8 forward family.

## The actual non-dark shape and the real late column

On the true eight live nonendpoints
let \(N=RP_2=(\lambda U)^\perp\)
with \(U=X(X-1)P_4,\ X=1-Y\).
In the pure-cubic branch the original
annihilators and true highest
mixed condition give
\(F_h(\Lambda)=F_h((1-Y)z)=0\).
The actual three vectors
\(\Lambda,z,Yz\) span \(N\) at
the certified mesh:
their determinant at the true
\(p,t,s\) slots is outward-proved
nonzero using the original old
latent aliases. Consequently
\(F_h|_N=\eta_h\mathcal F\),
where \(\mathcal F\) is the
unique normalized functional of
the exact prefix and \(\eta_h=F_h(z)\).
The physical \(Y\) in
\(F_h((1-Y)z)\) is not silently
renormalized; the exact prefix has
\(\mathcal F(Y_{\rm local} z)=\tau\).

The original spike-subtracted
\(F_h\) satisfies the exact Fubini
read on \(YP_4\). Define
\[
 Q_h(X)=I_Xh-Xg(X)I_1h,\qquad
 g=G_5/G_5(1).
\]
The continuous Jacobi identity
gives \(F_h=\lambda Q_h+\eta_h w\),
where \(w\) kills the actual
polynomials \(YP_4\) on the mesh
and \(w|_N=\mathcal F\).
Here \(\lambda Q_h\) kills \(N\)
since \(Q_h\in U\).
The stated characterization of
\(w\) is unique: if a covector
kills both \(N\) and \(YP_4\),
it is \(\lambda X(X-1)P\) with
\(P\in P_4\); degree-eleven
quadrature and the positive
continuous \(X(1-X)^2\) Gram
force \(P=0\).
Barycentric duality alternatively gives
\(w_i=W_2(y_i)/[y_i Q'(y_i)]\)
with \(W_2\in P_2\).
A true three-by-three system
binds its coefficients, whose
actual rank and nonzero three
possible final masses \(w_i\)
are outward-checked here.

On a live unshared column \(j\),
\(F_h(j)=C_h(j)\) is the
actual weighted outgoing adjoint.
This remains true in the needed
form for a **shared** \(r\):
let \(B_i[r]\) be its original
old-column tap in physical row \(i\).
With the literal \(r\) cardinal
\(q_r\), the true matrix identity
is
\(T_i(q_r)=\Theta_i(e_r)-B_i[r]\).
Pairing with \(\lambda h\)
and using \(\Theta(e_r)\in N\)
identifies the real \(r\) spike
as \(-\sum_i\lambda_i h(x_i)B_i[r]\).
Therefore
\(F_h(r)=\sum_i\lambda_i h(x_i)B_i[r]\).
In particular it is zero if \(r\)
is last and a multiple of the final
row's \(h\) reading if \(r\) is
penultimate. Thus no silent-column
premise is incorrectly imposed on
an earlier old shared row.

Let \(J,L\) be the penultimate and
last actual live labels. Either way
\(F_h(L)=0\), fixing \(\eta_h\).
For all \(h\in H\), only the actual
last stage can supply the penultimate
outgoing read:
\[
 Q_\bullet(x_J)
  -\frac{(w_J/\lambda_J)}{(w_L/\lambda_L)}
       Q_\bullet(x_L)
                 \quad\text{is proportional on \(H\) to}\quad
 h\mapsto h(x_L).
\]
Every division here is guarded
on the actual fixed mesh, including
all six permutations of the last
two labels.

## Exact algebraic/outward exclusion of each forward contact

On \(B_5=K P_3,\ K=X(X-1)\),
write \(h=K f\). Let \(V_J\) be
the row of the left-hand
functional just displayed on \(P_3\)
and \(E_L\) be evaluation on \(P_3\)
at actual \(x_L\).
They are independent on each pair:
the relevant nonzero two-by-two
pivot is explicitly checked.
The true canonical forward \(H\)
is the kernel of the actual contact
row
\[
 \Lambda_b(f)=K(a)f(a)-\omega K(b)f(b),
 \quad
 a=\frac{24-45b+20b^2}{30(1-b)^2},
 \quad b=2/\theta,\quad
 \omega=(2a/b)^3(3(2a/b)^2-15(2a/b)+20)/16 .
\]
The necessary row proportionality
would require \(\Lambda_b\) to
annihilate \(\ker(V_J,E_L)\).
On the two actual independent
kernel polynomials this gives
two simultaneous equations in \(b\).
All contact denominators are
from \(b,1-b\) and scalar units.
The exact common cleared factor is
a nonzero scalar multiple of
\(a(a-1)(a-b)\) after clearing
those denominators.
Thus only the genuinely forbidden
\(a=0,1,b\) strata are divided out.
The two resulting actual polynomials
have guarded exact degrees 8 and 9.

The fixed real mesh is enclosed by the
pinned contracting cube (kernel hash normalizes the final line break) and rationally
narrowed quartic root brackets.
The six actual Sylvester determinants
are certified by outward arithmetic
with signs \(-,-,+,-,-,+\) in increasing
ordered pair index, so none is zero.
That excludes even complex values of
the guarded forward contact parameter
for each necessary late pair,
and hence all six real tail schedules
on this exact fifth-compatible mesh.
The preceding order-11 control and
fifth-gate feasibility are unchanged.

## Replay

Python 3/SymPy/python-flint.
If the moving fifth packet is not a
sibling, set RK_MOVING_FIFTH_PACKET.
Its verified prefix dependency is
adjacent or RK_PREFIX_PACKET.

~~~sh
set -o pipefail
SYMPY_GROUND_TYPES=flint python3 -B late.py | cmp - verify.log
sha256sum -c MANIFEST.sha256
~~~
