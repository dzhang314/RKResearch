# Strict SDIRK7 mixed exceptional strides: a seven-label origin exit

This is a separate exact, written exclusion of arithmetic stride (1)
or (2) in either original-tableau mixed Z/A or A/Z chart, over a
characteristic-zero field. It assumes the same literal phase and
visible-weighted-seed guards as the native mixed line, a lower triangular
eight-stage tableau with one shared nonzero diagonal, and ordinary
`HasOrder 7`. It does **not** assume distinct actual clocks, all eight
weights nonzero, positivity, or a reverse ordinary order theorem.
The arithmetic leaf is checked in stock Lean. The dispatch of the
grouped cardinal reads from `HasOrder` is written below, not a new
native endpoint. The overall strict SDIRK7 stage bound is unchanged.

## 1. Exact centers and fixed sites

Work in the canonical scalar orientation with the Z bank first. In the
original Z/A tableau use the original normalized clocks (z c_i), where
(z=1/gamma). In the original A/Z tableau use the scalar labels
(z(1-c_{7-i})), with the correspondingly reindexed original weights
and normalized original seed. With zero-based ids these are the
orientations of `actual_ZA_anchored_contacts` and
`actual_AZ_anchored_contacts` in the
[actual anchor join](../strict-sdirk7-native-mixed-anchor-join/README.md).
The original-order power identities `actual_literal_uniform_power`
and `actual_literal_seed_zero_power` from the
[literal ingress](../strict-sdirk7-native-mixed-literal/README.md)
pay degrees (0,ldots,6) for the ordinary masses and
(0,ldots,4) for the weighted seeds, respectively, in both
orientations. The canonical seed on the first Z row is normalized to
one; in the reflected orientation this uses the genuine nonzero
terminal seed supplied by visibility.

The actual near-bank theorems in the
[front](../strict-sdirk7-native-front-phases/README.md) and
[rear](../strict-sdirk7-native-rear-phases/README.md) packets give
the zero bank clocks (1,1+u,3-u), its corresponding seeds
(1,s-2,s-2), (s=(1+u)(3-u)), and (u
e1).
The three arithmetic bank positions on the other side are
[
r_0=z-1-2v,qquad r_1=z-1-v,qquad r_2=z-1 .
]
Write (a,c) for the two intervening actual clocks. The
[actual quartic contacts](../strict-sdirk7-native-crossing-contacts/README.md)
earn (F_1(z)=0), (c=z-2=r_1) when (v=1), and
(F_2(z)=0), (c=z-1=r_2) when (v=2), with
[
F_1=z^4-24z^3+180z^2-480z+360,qquad
F_2=z^4-20z^3+120z^2-240z+120.
]
Their existing explicit Bézout identities show (T
e0) on the
respective quartic, using (z
e0) for stride one. The other true
center contact is (aT=zL). Independently, the following are
polynomial identities in the exact moment models:
[
((2z/3)-1)T-zL=zF_1/720 quad (v=1),qquad
((2z/3)-1/3)T-zL=F_2/90 quad (v=2).
]
Thus the five fixed labels are exactly (1,a,r_0,r_1,r_2), with
(a=2z/3-1) or (a=2z/3-1/3), respectively. The multiset of
eight physical clocks includes (c) at its actual duplicated rear
label, not an extra independent site.

The five fixed labels are pairwise distinct. Equalities of two
different affine forms force (z) to lie in
({0,2,3,4,6}) at stride one and
({2,4,6,8,14}) at stride two, unless the difference is a
nonzero constant. None of the listed values is a root of its quartic;
the exact arithmetic checker verifies each value.

## 2. No head-to-fixed hit

Let (f_5(X)=prod_{xin{1,a,r_0,r_1,r_2}}(X-x)). If one of
the two variable head clocks (1+u,3-u) hits any fixed label (t),
the other head clock is (4-t). Then the polynomial
(f_5(X)(X-(4-t))) of degree six vanishes at **every** physical
clock, including the true duplicated center. Ordinary order pays its
uniform mean (M_z), where (M_z(X^j)=z^j/(j+1)). Thus that mean
would be zero, regardless of the distribution of any repeated
physical weights.

The ten exact stock rows certify the contrary. Each integral numerator
[
D_{v,t}=420,3^6 M_z(f_5(X)(X-(4-t)))
]
has remainder (R_{v,t}) modulo (F_v), with an integer identity
(U F_v+V R_{v,t}=d
e0). If (D_{v,t}=F_v=0), this contradicts
characteristic zero. The five permissible tests per stride explicitly
include (t=1), even before a separate origin-clone guard is used.
No divisibility decision is based on rational root counts or a
finite-field search.

## 3. Seven distinct labels: the first three seed reads already suffice

There are now exactly seven distinct labels: the five fixed labels and
the two variable head labels, distinct because (u
e1). Let
(P_s(X)=X^2-4X+s) and (D(X)=f_5(X)P_s(X)), the monic nodal
polynomial of those seven labels. Group all ordinary masses at each
label (x) as (w_x), and all *weighted-seed* masses separately as
(m_x). This preserves their respective moment identities, whether a
group mass vanishes or not. For each grouped label,
[
W_x=M_z(D(X)/(X-x)),qquad w_xD'(x)=W_x.
]
This is ordinary degree-six exactness applied directly to the erased
nodal polynomial, not a claim about an arbitrary split inside the
duplicated group.

The five zero weighted-seed moments imply the existence of a polynomial
(q) of degree at most one with (m_xD'(x)=q(x)). Indeed the
(5	imes7) moment matrix has rank five by any square five-label
Vandermonde minor. The two-dimensional vector space
((q(x)/D'(x))_x), (deg qle1), lies in its kernel by the
degree-six coefficient of Lagrange interpolation of (q(X)X^j)
for (0le jle4), and is injective in (q). This is exactly the
needed two-dimensional kernel, including zero weights and zero
seeds.

Define (C_0=M_z((X-4)f_5)), (C_1=M_z(f_5)), and (C=C_0+C_1).
The variable head labels are both singleton and their actual seed
values equal (s-2). Their erased polynomials are
(f_5(X)(X-(4-x))), so the two true head reads force
[
q(X)=(s-2)(C_0+C_1X).
]
No cancellation of (s-2) is used. The true origin (1) is also
singleton with seed one, so (q(1)=W_1). Set
(V=M_z(f_5(X)/(X-1))). The exact factorization
(P_s=(X-1)(X-3)+(s-3)) gives the **universal** origin identity
[
W_1-(s-2)C=(s-3)(V-C).
]
It is an identity before quartic reduction, and needs no physical
stage at a formal root of an auxiliary polynomial.

The two remaining integer rows verify that (V-C) is nonzero on the
quartics. Its remainders over the rationals are
[
rac{499z^3-6840z^2+22260z-15480}{1260}
quad (v=1),qquad
rac{29z^3-400z^2+1188z-672}{63}
quad (v=2),
]
each coprime to the correct quartic by explicit exact integer Bézout
after multiplying by (420,3^5). Hence (s=3), which means
one of those two head labels equals (1), contrary to section 2.
No fourth-read test, rear weight denominator, sign assumption, or
extra normalizer is used.

## Replay

Run
```sh
sha256sum -c manifest.sha256
python3 -B check-extra-hit.py --verify SDIRKSevenQuarticHitReceipt.lean
```
with SymPy. The Python reconstruction includes the two center
identities, exact collision census, ten extra-hit remainders, and two
universal origin rows, verifies the coefficient identities exactly,
and compares the Lean data byte-for-byte. The stock Lean checker uses
a separate dense integer-list multiplication, a bivariate product
recurrence and the literal (420/(j+1)) coefficients. It checks
each supplied quotient and Bézout identity with `decide +kernel`;
there is no compiler-backed arithmetic axiom. The intended
stock releases are Lean 4.34.1, 4.35.0, 4.36.0 and 4.37.0-rc1.
`SDIRKSevenQuarticHitReceipt` imports only the sibling
`SDIRKSevenQuarticHitChecker`, which imports `Init`.
