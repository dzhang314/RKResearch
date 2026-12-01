# Original real DIRK14 M6: saturated affine reflection requires a common terminal root

**Exact scope.** Real ordinary order 14, width 19, full E11,
original M6 double gain E7 to E8, true invariant-core
dimensions k=0,z=2, some nonzero numerical q pool, and the
actual cubic adjoint d=q(C−ρ) for a real ρ (nonconstant
affine factor, normalized). Suppose f5=4. In the original
terminal expression e_s=G(c)+u_s+wS(c), G=xD and
deg S<=3, necessarily S!=0 and gcd(G,S) has positive
degree. In particular the coprime terminal fork is impossible.
All common-root forks and the unsaturated f5=3 case are
outside this proof. There is no change to the unrestricted
real DIRK14 interval.

Use the original M6 flags and numerical spine from the
[original low-core proof](../dirk14-m6-original-low-core-exits/README.md):
actual F6=U_f+wP2, M6=qP4, M7^0=qP5, q_s=0,
and the full physical trace (1,U_f,w) at each numerical clock
because k=0. Here q annihilates neither the whole true E8
nor necessarily later actual forward grades. The numerical
scalar moments q P11 and headed moments qw P7 both vanish.
The true d, not q, annihilates E10.

## 1. Saturated local trace and the support budget

By saturation, F5=U_f+wP1 **as actual spaces**. Let u be
any local component of U_f supported at one numerical clock.
The pointwise covector d times u kills every true E5 vector:
these products cost 5+5 and d annihilates E10. The tested
E5 local trace already contains 1,U_f,w, so d_i u_i=0
pointwise. The same conclusion b_i u_i=0 follows from
b u∈M6=qP4 and its localized support: nonzero numerical q
pools and moments through eleven give at least thirteen
distinct q-supported labels, so the multiplier is zero at
at least twelve other labels. In particular off ρ every
stage touched by U_f has **both** b_i=q_i=0. Such a raw
nonendpoint axis itself lies in U_f by the literal
Ann M7^0 and positive x(1−x) Gram argument of the
[full-fourth proof §1](../dirk14-m6-corefree-two-forward-constant-full-fourth-exclusion/README.md).
Only that literal-axis criterion is used from the constant
proof; we do not use its d=q hypothesis or its stronger
q pairings. Both literal marked endpoints vanish on U_f.

Write r for the dimension of the ρ-local part of U_f,
including r=0 when absent. The off-ρ core has exactly
2−r literal q-silent axes and costs that many physical
coordinates. In the nonterminal pole block, if there is
a nonzero raw q entry, q is a nonzero covector annihilating
the r-dimensional local U_f (since q kills genuine E6).
Thus this block has at least r+1 physical rows and can
contribute at most one raw-q-supported **numerical** label.
If q is entirely zero there, it contains at least r
physical rows and contributes none. Counting separately
the literal q_s=0 terminal, even if its numeric clock 1
equals ρ, gives the bound

    number of distinct raw-q-supported numerical labels <=19−1−2=16.

This is a bound on raw support labels, not just on nonzero
numerical pools. It therefore allows compensation at a
pole with zero pooled q and nonzero pooled qw.

The literal terminal and pointwise d u_s=0 give
d_i (G(c_i)+w_i S(c_i))=0 for every row. If S were
identically zero, all q-live labels would be at the seven
roots of G or the one affine root of d, at most eight
labels, contradicting the thirteen needed. Hence S!=0.

## 2. Coprime compensation using only the true linear q reads

Suppose G and S are coprime. At every q-live raw row
outside ρ the terminal equation now gives w=−G/S, with
S nonzero (otherwise G and S share a root). Write Q_x and
W_x for the actual numerical q and q w pools at x.
The total q(G+wS) vanishes by qP11 and qwP7, and this
contraction already vanishes pointwise outside ρ. Hence

    G(ρ) Q_ρ + S(ρ) W_ρ = 0.

This is a **linear pooled** statement; it is not a
quadratic fit at the physical pole. Define a numerical
signed measure λ on raw-q-supported labels by
λ_x=Q_x/S(x) off ρ. When S(ρ)!=0 use the same formula
at ρ. When S(ρ)=0, coprimality gives G(ρ)!=0, Q_ρ=0;
use the synthetic **numerical** λ_ρ=−W_ρ/G(ρ). Zero
values at an absent pole are understood. Then on every
numeric label Q=Sλ and W=−Gλ, including the pole.
No raw row is divided by its zero d factor. At most
sixteen labels support λ, and λ!=0 since Q!=0.

Put s=deg S (0<=s<=3). The actual q and qw moments say
λ kills S P11 and G P7. Their dimensions are 12 and 8;
their intersection consists of multiples of S G of degree
at most 11+s and has dimension 5, as G has degree seven.
Their sum is exactly P14 by dimension and degree. Therefore

    λ(P14)=0.

The extra information needed is not q(w²), which is unearned.
It is exactly the three true grade-ten products of w and Cw:

    d(w²)=d(w·Cw)=d((Cw)²)=0.

Equivalently d(w² p(c))=0 for each p∈P2, by linearity on
these three particular products. No general clock shift of
grade-ten vectors is claimed. Put ℓ=x−ρ.

## 3. All pole multiplicities, with no unsupported quadratic fit

If S(ρ)!=0, then S is nonzero everywhere on λ support and
ν=λ/S is defined. At every nonpole physical q-live row
w=−G/S, and d is zero on the entire pole. Thus the true
three quadratic reads give ν(ℓ G² P2)=0. Also
ν(S P14)=0. If S is constant, ν kills P14 and the leading
term of ℓ G² gives the missing degree-15 moment. Otherwise
gcd(S,ℓ G²)=1. For s=1,2,3 use respectively the polynomial
multipliers P0,P1,P2 of ℓ G²: their classes span the
s-dimensional quotient modulo S, and their degrees are
at most 14+s, the top degree of S P14. Consequently ν
kills full P_(14+s), hence P15.

If S(ρ)=0, write S=ℓ^m S0 with 1<=m<=3 and
S0(ρ)!=0. The same base moment λ(P14)=0 holds,
including its synthetic component. Set μ=λ/S0
where λ is supported; this division is defined also at
ρ. The square values away from the pole are

    (d w²)_x = μ_x G(x)^2 ℓ(x)^(1−m),

whereas the actual d w² on the pole is zero.
The following repays each multiplicity separately.

* **m=1.** Use the true square tests with p=ℓ P1
  (degree at most two). They erase the synthetic pole
  contribution as well and say μ(ℓ G² P1)=0.
  Also μ(S0 P14)=0. If S0 is constant then ℓG² has
  degree fifteen and supplies the missing read. If
  deg S0 is one or two, use respectively P0 or P1
  within the displayed tests: coprimality with ℓG² and
  the degree bound 14+deg S0 give all P15 as above.
* **m=2.** Use the true test p=ℓ², getting
  μ(ℓ G²)=0 with no pole contamination. Here deg S0<=1,
  and the same degree-fifteen or one-dimensional
  complement argument applies.
* **m=3.** Now S0 is constant. The p=ℓ² test gives
  μ(G²)-μ_ρ G(ρ)^2=0. The first term vanishes already
  by λ(P14). Coprimality gives G(ρ)!=0, so the
  **synthetic** λ_ρ is zero. Define ν=λ/ℓ on the
  remaining support, without dividing by zero. The
  true p=ℓ test now gives ν(G²)=0, and ν(ℓ P14)=0
  by λ(P14). Since G(ρ)!=0 this supplies all P15.
  There is still no claim that the raw q entries at
  the pole individually vanished.

In every case a nonzero numerical measure on at most sixteen
labels annihilates P15, contradicted by the ordinary
Lagrange cardinals on its distinct support. This completes
the affine saturated coprime-terminal fork.

~~~sh
bash replay.sh
sha256sum -c SHA256SUMS
~~~

The replay binds the original flags and the literal-axis
criterion. No new finite census, compiler check, or ordered
field extension is asserted.
