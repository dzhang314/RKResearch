# Direct q-first clock projection and the two fixed linear fibres

**Result.** Retain the original real strict width-nineteen ordinary
rooted ERK12 protected two/five full-spread active nonfixed
marker pole in the **q-first** inlet, with its later peer
at physical 12 through 15. The actual \(z=c_6/c_3\)
must be a root of one of five explicitly specified
integer polynomials of degrees \(2,25,133,155,599\).
In particular the two further fixed fibres \(z=3,5/3\)
are excluded without any grade-seven test. This is
an exact finite narrowing, not exclusion of the five
remaining components or of width nineteen generally.

Use the [regular finite-prefix proof](../erk12-nineteen-protected-two-five-nonfixed-pole-q-first-regular-finite/README.md)
for its true \(D(r)D(x)\ne0\), original scalar guards,
and genuine quintics \(F_1(z,t),F_2(z,r,t)\), which
share the original \(t=c_3\).
Use its primitive \(R_3(z,r,t)\) of degrees
\((34,18,10)\), the actual padded \(x\)-resultant
of the true clean10 quadratic with the original
clean10 marker cubic. At the genuine normalized
\(r=c_8/c_3\) we have both \(F_2=R_3=0\).
The degree-five \(F_2\) in \(r\) and degree-eighteen
\(R_3\) do not need to retain those degrees at any
given actual \(z,t\).

## 1. Two exact projection orders

Take the original characteristic-zero padded
projection \(U(z,t)=\operatorname{Res}_r(F_2,R_3)\).
It has bidegrees \((206,140)\) in \(z,t\).
The exact factorization, up to nonzero content, is
\[
 U=z^{12}(z-2)^9(z-3)^6(3z-5)^6(9z^2-46z+60)^6
                 U_\ell(z,t)^6 U_m(z,t),
\]
where \(U_\ell\) has degrees \((2,5)\), and \(U_m\)
has degrees \((149,110)\). In fact
\(U_\ell\) is proportional to the original leading
\(r\)-coefficient of \(F_2\).
This last identity matters if that leading piece
is the reason the determinant is zero: it does **not**
by itself assert an actual common \(r\) on that piece.

The original guard excludes \(z=0,2\).
The quadratic \(9z^2-46z+60\) has discriminant
\(-44\). The two remaining linear fibres \(z=3,5/3\)
are considered separately below. Otherwise the original
\(t\) is common to \(F_1\) and \(U_\ell\) or \(U_m\).
The exact padded \(t\)-resultants are
\[
 \begin{aligned}
 \operatorname{Res}_t(F_1,U_\ell)
      &=\text{const}\cdot G_{25}(z),\\
 \operatorname{Res}_t(F_1,U_m)
      &=\text{const}\cdot
         z^{91}(z-2)^{30}P(z)^{16}(11z^2-50z+40)^5
                              G_{133}(z)G_{155}(z)G_{599}(z).
 \end{aligned}
\]
Here \(P(z)=3z^2-15z+20>0\). The degree subscripts
are exact, and the replay computes the actual
primitive integer factors, not only their images
at a prime. In particular \(G_{155}\) is the same
degree-155 factor seen in the
[clean10 singular computation](../erk12-nineteen-protected-two-five-nonfixed-pole-q-first-late-singular/README.md#2-the-singularity-at-physical-clean10-is-impossible).
That does **not** discard it here: a formal singular
common root need not have been the original regular
\(x\). Similarly, \(11z^2-50z+40\) has positive
discriminant and is retained. All uses of resultants
are padded finite-root necessary tests even if
the specialized degrees drop.

## 2. Actual fixed linear fibres

At \(z=3\) the exact \(R_3(3,r,t)\) has factor
\((r-4)^6\) times a polynomial of degrees
\((12,10)\) in \(r,t\). But \(r=4\) gives actual
\(D(r)=0\), excluded independently. Thus the
degree-\((12,10)\) polynomial must vanish at the
actual \(r,t\). Its padded \(r\)-resultant against
the full specialized \(F_2\) has degree 110 in \(t\)
and constant rational gcd with the original
specialized \(F_1\). This is impossible.

At \(z=5/3\) the exact \(R_3(5/3,r,t)\), after
clearing a nonzero rational scalar, has factor
\(r^3\) times a polynomial of degrees \((15,10)\).
Literal \(r\ne0\) allows removal of the first
factor. The corresponding padded \(r\)-projection
with the full specialized \(F_2\) has degree 125
in \(t\), again with constant rational gcd with the
original specialized \(F_1\). No sign, numerical
approximation, or degree-preserving specialization
assumption is used here.

Run `python -B replay.py` with SymPy and python-flint,
after the regular-finite sibling. The exact bivariate
\(r\)-resultant is the largest computation; it may
take a few minutes. The actual fixed fibres and
all displayed factors are replayed in characteristic
zero. There is no native Lean or improved
unrestricted real-stage claim.
