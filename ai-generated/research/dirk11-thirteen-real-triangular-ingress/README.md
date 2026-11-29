# A directly guarded real scalar branch for the 13-stage DIRK11 construction

This is an alternative **real** ingress to the already exact
[algebraic K3 construction](../dirk11-thirteen-k3-short-flag/REAL-ORDER11.md).
It does not use an irreducibility computation, infer an exact zero from
a residue, or rely on numeric root approximations. Monotonic triangular
brackets and exact rational endpoint signs give a real solution to the
four branch equations. It keeps the subsequent tableau and order
proof separate.

The accompanying Lean modules prove the topology of triangular
selection, the actual seven-node real quadrature, and exact elementary
integration identities. They do **not** yet certify the full numeric
bracket replay or assemble this tuple into a Lean width-13 tableau.

## 1. A fixed real interval and exact triangular equations

The rational parameter bracket is
$$
 I_z=[0.45040224444887847363393660467584,\
      0.45040224444887847363393660467589].
$$
For $z$ in this bracket put
$H_z(X)=J_4(z)J_5(zX)-J_5(z)J_4(zX)$, with the exact shifted
Jacobi polynomials of the original construction. Let $Q_z$ be the
monic normalization of $H_z(X)/(X-1)$; divisibility is immediate,
and the leading coefficient is nonzero throughout the interval.
Use the three full sweep brackets:
| Variable | Exact center | Radius |
|---|---:|---:|
| $a$ | $0.47744274615695296768863744640$ | $3\cdot10^{-24}$ |
| $p$ | $-1.88369812682498645899826879025$ | $3\cdot10^{-22}$ |
| $r$ | $0.79378956339712062309928991082$ | $3\cdot10^{-20}$ |

First solve $Q_z(a)=0$. With $S=Q_z/(X-a)=X^3+s_2X^2+s_1X+s_0$,
next solve
$$p^3+(s_1-3s_2-s_0)p^2/2+(6s_1-9s_0)p/2-9s_0=0.$$
Finally solve the first cubic $F(r)=0$ given by
$$F(X)=C(X)[B(X)+X-1]-(X-1)B(X)^2.$$
Here $H=12[p^2(s_2-p)-(p+6)s_0]$,
$\lambda=p^3/H$, $\ell=1/4-\lambda$,
$\mu=p(p+6)s_0/H$, and
$$B(X)=\ell X-\mu,\qquad
 C(X)=\frac{((8p+6)X-2p)B(X)-pX(X-1)}{10(2p+3)}.$$
The arithmetic code uses synthetic division, i.e. the displayed
polynomial quotients are defined even on the boxes before the root is
known. When the preceding equation holds, its remainder vanishes.

[The replay](audit_intervals.py) establishes opposite endpoint signs
and strictly signed derivatives on each **entire** relevant box. It
does not have to approximate the functions $a(z),p(z),r(z)$ to advance
to the fourth equation. The three selected roots are unique, and
they vary continuously by the compact closed-graph theorem. One can
also use the intermediate value theorem plus a convergent subsequence
in the fixed compact bracket to prove the same continuity. The small
endpoint boxes in [bounds.txt](bounds.txt) are proved separately and
lie inside the uniform boxes, so they contain the same selected roots.

## 2. Closing the genuine second contact

With $L_2(X)=(X-1)B(X)-[1+(r-1)/B(r)]C(X)$, set
$s=-[X]L_2/[X^2]L_2-r$. From $F(r)=0$ and the live $B(r)$, the
number $r$ is one root of $L_2$ and $s$ is the other.
Write $R=XS$, $\delta=IR-I(XR)$ with $I$ anchored integration
from zero, $H_c=XJ_4(zX)$, and let
$P_g=X(X^2+pX+p^2/(p+6))+p^3S/(H B(1))$.
All bars now mean the remainder **after dividing by $P_g$**
in the four-dimensional algebra with modulus $(X-1)S$.
Set
$$
 \varepsilon=\overline{\delta}(r)/\overline{H_c}(r),\qquad
 \Gamma=\overline{\delta}-\varepsilon\overline{H_c}.
$$
Then $\Gamma(r)=0$ identically on the sweep. The only missing scalar
equation is **$\Gamma(s)=0$**. The exact endpoint enclosures, whose
integer numerators are in [bounds.txt](bounds.txt), give
$$
 \Gamma(s(z_{\rm left}))<-1.79\cdot10^{-30},\qquad
 \Gamma(s(z_{\rm right}))>2.15\cdot10^{-30}.
$$
Every fixed pivot of the four-sample inverse is nonzero throughout
the sweep, so this contact is continuous. IVT therefore gives a
simultaneous real branch in the open parameter interval. Set
$\tau=-[X^2]\Gamma/[X^3]\Gamma-r-s$; the monic cubic trace supplies
the third root. Its leading coefficient is nonzero.

There is also a real D360 root in the same narrow bracket: the last
line of the replay independently evaluates the actual 361 integer
coefficients at both endpoints (clearing their integer denominators).
This is a separate check, not an inference that two IVT roots with
possibly different definitions coincide. Identifying the selected
tuple with the D360 cofactor tuple uses the existing algebraic
projection and is not necessary for the direct real branch equations.

## 3. Remaining real construction guards

Fix reversed ordinary order $(j,k,l)$ as in the extra disjoint
brackets of the replay. Their live end signs give three other roots
of $Q_z$; the fourth is $a$. The two normalized Radau numbers are
$(6\pm\sqrt6)/10$ in the indicated order; a rational square bound
verifies the enclosure used. For the tied dirty clock, all twelve
fixed labels are pairwise distinct, the two physical stages at $a$
remain separate, every ordinary cardinal weight is positive, every
ghost mass is nonzero, and the five old/fifth fixed $g$ masses are
nonzero. Also checked are the cubic calibration denominators,
$\Gamma(a),\Gamma(X_x),\Gamma(X_y)$, the relative monomial and
clock guards required by the square solves, and the nonzero factor
$U_F$ in the short [second-marker transfer](../dirk11-thirteen-k3-short-flag/SECOND-MARKER.md).
Ordinary weighted/Vandermonde solves then only divide by these weights,
distinct node differences and the small integer constants. The
order-twelve bush is nonzero because $J_5(z)<0<J_4(z)$.

Combined with the small exact symbolic identities and rooted proof
in the [prior construction](../dirk11-thirteen-k3-short-flag/REAL-ORDER11.md),
these are directly verifiable real ingress data, independent of the
global irreducibility and modular rank guards. This packet does not
reprove those subsequent matrix identities or infer other real places.

## 4. Native modules and remaining work

* [DIRK11RealRootSelection.lean](../../lean/RKCert/ReviewedNative/DIRK11RealRootSelection.lean)
  proves `Branch.exists_triangular_contact`: jointly continuous
  equations with unique roots in each compact bracket and final
  strict opposite endpoint signs have the desired simultaneous
  real solution. The proof uses the compact closed-graph theorem.
* [DIRK11RealJacobiPencil.lean](../../lean/RKCert/ReviewedNative/DIRK11RealJacobiPencil.lean)
  proves `Jacobi.exists_real_d360_quadrature` with concrete selected
  D360 root, two pure endpoints, five distinct interior nodes,
  and the solved signed seven-node rule exact through degree ten.
  The exact Jacobi sign/interlacing proof works throughout
  $(4/9,5/11)$ and proves $J_4(z)>0$ and $-1<J_5(z)/J_4(z)<0$.
* [DIRK11GhostMoments.lean](../../lean/RKCert/ReviewedNative/DIRK11GhostMoments.lean)
  proves the coefficient antiderivative, exact integration by parts,
  the two anchored Radau orthogonality reads, and the six-to-eight
  monic quotient/remainder transfer. The degree-six annihilator
  and its two zero quotient integrals still need their concrete
  matrix-polynomial bridge.

The next kernel tasks are (i) feed the rational interval gates above
to the topology theorem, (ii) connect the literal $N$ reconstruction
and primitive/adjoint identities to the existing native flag.
None of these new Lean modules claims an end-to-end width-13 instance.

## Replay

    python3 -B audit_intervals.py
    cd ../../lean
    lake build RKCert.ReviewedNative.DIRK11RealRootSelection
    lake build RKCert.ReviewedNative.DIRK11RealJacobiPencil
    lake build RKCert.ReviewedNative.DIRK11GhostMoments

The Python replay requires only the standard library. Its interval
arithmetic stores integer endpoint numerators over $10^{86}$,
rounds each operation outward and checks every attempted inversion
against zero. The sign/guard decisions do not use floating point.
See [verified.txt](verified.txt) for the native results.
