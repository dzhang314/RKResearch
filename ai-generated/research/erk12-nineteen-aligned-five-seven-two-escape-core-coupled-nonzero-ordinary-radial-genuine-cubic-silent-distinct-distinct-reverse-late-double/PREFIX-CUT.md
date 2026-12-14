# A forward rank certificate for the next ERK coupling

This lemma concerns an actual strict tableau with at least nine
stages over \(\mathbb R\). It does not require an adjoint flag,
a terminal marker, a fitted head, or an order-twelve assumption.
It uses the stated grade-four through grade-six spaces as inputs.
In its two existing clients those spaces come from the actual
two-escape core.

Normalize by a nonzero \(\tau=c_3\). Let
\(x_i\coloneqq c_i/\tau\), \(Z\coloneqq C/\tau\), and
\(N\coloneqq A/\tau\). Multiplication by \(Z\) has scalar model
multiplication by \(x\), and \(N\) has scalar model \(J\), the
primitive from zero. Assume \(e_2\in F_2\), so the compensation at physical row 2 does not increase the grade. Let \(V\) be a genuine grade-three pure
column and \(w\) a grade-five pure column. Suppose
\[
 F_4=\langle e_2,V P_1\rangle,\quad
 F_5=\langle e_2,V P_2,w\rangle,\quad
 F_6=\langle e_2,V P_3,w P_1\rangle.
\]
Polynomial factors are evaluated at the normalized clocks.
Assume \(x_1=0,\ x_3=1,\ V_3=1,\ x_4=x_5=2,\ V_4\ne V_5\).
The two clocks \(x_6,x_7\) avoid \(0,1,2\). If distinct,
assume \(V_i=f(x_i)\) for \(i=6,7\), where
\(f(x)\coloneqq x^2(2-x)\). If equal, assume \(V_6\ne V_7\).
No condition on the clocks or head values at 8 and 9 is needed.

Let \(p\) be the scalar column \(x(x-1)(x-2)\), compensated at
physical 2 by subtracting its second entry times \(e_2\).
Define the genuine grade-four input
\[
 H\coloneqq
 \begin{cases}
 4Np,& x_6\ne x_7,\\
 Z(Z-I)(Z-2I)(Z-x_6 I)\mathbf1
     \text{ compensated at physical 2},&x_6=x_7 .
 \end{cases}                                                    \tag{1}
\]
Then \(H\) vanishes through 7. If \(H_8\ne0\), the first eight
reads on \(F_6\) are injective and
\[
                         (ZN-NZ-N^2)H=0 .                        \tag{2}
\]
In particular \(x_8\ne x_9\) forces \(NH\) to vanish through 9,
whether or not \(H_8\) vanishes.

## Proof

Strictness gives \(Np=0\) through 6, with scalar model
\(Jp=x^2(x-2)^2/4\). The two reads at 2 and the read at 1
determine its \(V P_1\) correction:
\[
                   4Np=x^2(x-2)^2+(x-2)V
                   \quad\text{off physical 2}.                 \tag{3}
\]
In the distinct case this clears physical 7 by its assumed head
value. In the paired case (1) clears physical 7 directly.

Write \(T\coloneqq J(\operatorname{model}H)\). It is nonzero at
2 in either case. Since \(NH\in E_5\) vanishes through 8,
its representation \(T+e_2\alpha+V q_2+w\lambda\) has
\(\lambda\ne0\), by the two different \(V\)-reads at 2.
Consequently the restriction of \(F_6\) to rows 3–8 is the
restriction of \(V P_3+T P_1\). If these six columns are
independent there, the additional earlier \(e_2\)-read gives
the desired injectivity on \(F_6\). We prove independence
whenever \(H_8\ne0\).

**Distinct sixth and seventh clocks.** A dependence forces both
polynomial multipliers to vanish at 2. Divide them by \(x-2\).
The constant coefficient of \(T\) in the resulting relation is
nonzero: otherwise the remaining quadratic multiplying \(V\)
would vanish at the three distinct nonzero-head labels
\(1,x_6,x_7\). Thus
\[
                  T(x_i)=V_i L_2(x_i),\qquad i=3,6,7,8,
                  \quad L_2\in P_2 .                             \tag{4}
\]
Now \(N^2H\in E_6\) vanishes through 8. Its scalar model
\(B_0\coloneqq JT\) agrees there with a member of \(V P_3+T P_1\).
Subtract \(B_0(2)T/T(2)\) and divide by \(x-2\) at the
four reads. The result agrees with \(V\) times a quadratic
there, using (4). Direct integration gives
\[
        \frac{B_0-B_0(2)T/T(2)}{x-2}-T=\frac{x(x-2)}6 f(x).
\]
The first three reads uniquely determine the quadratic on the
right after replacing \(f\) by \(V\). The fourth gives
\(x_8(x_8-2)(V_8-f(x_8))=0\). By (3) and \(H_8\ne0\) this
forces \(x_8=0,\ V_8\ne0\). Then (4) gives \(L_2(0)=0\).
At \(1,x_6,x_7\), (4) and
\(T=x^3(3x^2-15x+20)/15\) say the cubic
\((x-2)L_2+x(3x^2-15x+20)/15\) vanishes. It also vanishes
at 0 but not at 2. This is impossible.

**Paired sixth and seventh clocks.** Set \(s\coloneqq x_6=x_7\).
Now
\[
 T(2)=-4/15,qquad T(s)=-s^3(3s^2-15s+20)/60\ne0 .
\]
In a dependence the two pairs kill the affine multiplier of
\(T\); the cubic multiplier of \(V\) has roots \(2,s,1\).
Since \(H_8\ne0\), the eighth clock is outside \(0,1,2,s\)
and dependence requires \(V_8=0\).
Advance both \(NH\) and the compensated grade-five input
\((x-2)(x-s)(x-V)\), each zero through 7. Their scalar models
\(B_1=JT\) and \(B_2=J[x(x-2)(x-s)]\) agree through 8 with
members of \(V P_3+T P_1\). In each case the affine coefficient
\(L_i\) on \(T\) is determined at \(2,s\) by the two pair
reads. Thus \(B_i(x_8)-T(x_8)L_i(x_8)=0\) for \(i=1,2\).
The two polynomials
\[
                    \frac{B_i-TL_i}{x^2(x-2)(x-s)}
\]
have degree at most two and resultant
\(-s(s-2)^2/[144(3s^2-15s+20)]\ne0\).
All divisors at the eighth clock are nonzero. This is again
impossible.

The shared identity \(xJ-Jx-J^2=0\) puts
\((ZN-NZ-N^2)H\) genuinely in \(F_6\). It vanishes through 8
by strictness, so the injectivity just proved gives (2) when
\(H_8\ne0\). Its ninth entry is
\((x_9-x_8)N_{98}H_8\). If \(H_8=0\), strictness already
gives \((NH)_9=0\). This proves the last claim.

## How the clients supply the early reads

In the [genuinely coupled radial chart](ACTUAL-TAIL.md) the
full local \(E_6\) rank and the physical cap at the filled
clock 2 give the required ingress. Indeed (3) applies before
any assumptions on rows 6 or 7. The sixth clock cannot be 2,
so \(V_6=f(x_6)\). Also \(4N^2p\) is zero through 7 and its
scalar model \(J(x^2(x-2)^2)\) is nonzero at 2. Its true
grade-five representation makes \(w_i\) an affine function
of \(V_i\) at a fixed clock through 7. Thus a sixth clock
0 or 1 would duplicate the \(1,e_2,V,w\) features of the
first or third row there. The two reads at 2 and the reads
at \(1,x_6\) now separate the four columns \(V P_2+wP_0\):
the \(w\)-coefficient and the quadratic's value at 2 first
vanish by the pair, then its values at \(1,x_6\). Along
with the second read this gives injectivity through 6 on
\(F_5\). Apply it to \((ZN-NZ-N^2)p\in F_5\), zero through
6. At row 7 a distinct clock forces \(N_{76}=0\), hence
\((Np)_7=0\) and \(V_7=f(x_7)\); the same duplicate check
excludes 0 and 1. At equal clocks the two \(V\)-reads
must differ by the already established affine description
of \(w\) and full local rank.

The [six-quiet raw-seventh proof](../erk12-nineteen-aligned-five-seven-two-escape-core-zero-cubic-image-zero-marker-raw-seven-mixed-inlet/README.md#1-the-actual-fresh-seventh-row)
already proves the stronger distinct-clock ingress directly.
Its compensated \(\mathbf K=(x-2)(V-f)\) is precisely \(4Np\)
by (3), including the zero second read. Its nonzero eighth
read (fresh clean or fresh nonzero head) therefore supplies
(2) without the separate grade-six calibrated commutator in
its §3. This is a shorter proof of that identity, not a change
to the archive or to its subsequent two-clean exclusions.
