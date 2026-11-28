# Closure of the normalized two-pre-fourth ghost chart

> **Withdrawn: normalization error.** The literal first weighted sample gives
> the value of the raw commuting cubic. If its leading coefficient is
> \(\alpha\ne0\), the monic cubic has first-clock value
> \(j^3/(6\alpha)\), not \(j^3/6\). No argument here forces
> \(\alpha=1\). The computations and Lean identities below are kept
> for the research record; they do not exclude these factors for actual
> tableaux. The two-pre-fourth case remains open. The unrestricted real
> DIRK11 interval remains 13–14.

**Result.** In the normalized characteristic-zero no-local/no-early
pointwise-zero one-physical-dirty DIRK11/13 chart, there cannot be
two \(h\)-only ghosts before the fourth proper weighted reverse
row. This excludes either physical continuation after the fourth.
It uses both the
[expanded exact anchor](../dirk11-thirteen-invisible-two-pre-fourth-expanded-anchor/README.md)
and the
[first-clock eight-factor exclusion](../dirk11-thirteen-invisible-two-pre-fourth-first-clock/README.md).
The three exceptional factors left by the latter are now
excluded without recovering the original amplitude or the
original slope cofactor. This is a **normalized chart closure**,
not a new unrestricted stage bound, and says nothing yet
about exactly-one-pre-fourth or weighted-fourth-first.

## 1. Monic first-clock replacement

Let \(j\) be the actual first proper reverse weight, which
is nonzero. In addition to the prior gauge at the fourth
proper row, use a temporary gauge \(Y=X/j\), renormalizing
the primitive operator and cubic row by the proper powers of
\(j\). The first old clock is now \(Y=1\). Continue writing
\(S=Y^3+s_2Y^2+s_1Y+s_0\) for its new old monic hull and
\(P=Y(Y^2+pY+u)\). The true first-clock read gives
\(P(1)=1/6\), so \(u=-5/6-p\). The true first primitive
gives \(B(1)=-1-p\); for \(B=\ell Y-\mu\) this reads
\(\mu=\ell+1+p\). These statements do not divide by
\(\ell+1\) or say which old clock is smallest as a number.

Use the true old-weight relation \(IP-BP=\lambda YS\),
\(\lambda=1/4-\ell\). From its \(Y^3\) coefficient and
the already proved expression for \(\mu\), define
\[
 L=1+s_2-p,\quad D=\frac43p+1-\frac14 s_2,\quad
 M=(1+p)L-D .
\]
Then \(\ell L=-D\) and \(\mu L=M\) exactly.
Multiply its \(Y\) coefficient \(\mu u=\lambda s_0\)
by \(L\). The true necessary polynomial is the **monic cubic**
\[
 \begin{aligned}
 Q_p &=M(-5/6-p)-(L/4+D)s_0\\
     &=p^3+(13/6-s_2)p^2+
           (10/9-25s_2/12-13s_0/12)p-25s_2/24-5s_0/4.
 \end{aligned}
\]
The leading coefficient is always one. In particular a
degree drop of the original amplitude cubic has no role
in this reconstruction. Neither \(L\) nor \(D\) nor \(M\)
is inverted.

The actual first ghost still has \(C(q)=0\) and \(B(q)=0\),
and \(\ell\ne0\). On the old roots, \(I^2P=CP\).
Write \(C=(\alpha+\beta Y)B\) with field scalars.
If \(L\ne0\), the old remainder coefficient column of
\(I^2P/Y\) is in the span of the remainder columns of
\[
 (-DY-M)(P/Y),\qquad Y(-DY-M)(P/Y),
\]
because \(LB=-DY-M\). Their three-column determinant
\(\mathcal E\) in the monic \(S\) quotient is zero.
If \(L=0\), the true relations give \(D=M=0\), so the
first two columns are zero directly and the same
determinant still vanishes. This is a necessary polynomial
condition on **all** actual first-clock solutions, not only
a generic division branch. The checker happens also to verify
a nonzero \(13s_2+28\) norm at each selected place, separately.

## 2. The three entire factor exclusions

For each of the three untouched exact monic irreducible factors
of the degree-292 exceptional polynomial, range over **all**
proper fifth clocks \(a\) with the monic complementary quartic,
and then **all** possible first \(j\) with the monic cubic on
the other three old clocks. Work in the above gauge at \(j\)
and append the **full monic** \(Q_p\), giving total rank
\(4\cdot3\cdot3=36\). For each \(a,j\) no actual order of old
rows other than identifying the physical first is required.
The actual \(j\) and the ordinary quartic leader are the
only nonconstant inversions. The determinant on the old
normalized cubic uses no inversion. The selected finite
place verifies these operations are units in the entire
residue tower and that the absolute norm of \(\mathcal E\)
is nonzero. Thus \(\mathcal E\) is an exact
characteristic-zero unit in the corresponding whole
tower, ruling out any actual evaluation homomorphism.
Just as for the earlier eight factors, no integrality
of a proposed tableau's entries is assumed.

Factors are in the fixed order
(degree, ascending rational coefficient tuple compared as strings).
The remaining exact residues are:

| Factor index | Degree | Prime | Irreducible residue place (ascending) | Norm (ascending) |
| --- | ---: | ---: | --- | --- |
| 0 | 12 | 127 | \(84,1\) | \(53\) |
| 1 | 12 | 103 | \(50,90,73,40,1\) | \(61,28,81,34\) |
| 7 | 60 | 103 | \(42,1\) | \(74\) |

The first-clock packet already excluded all three regular
factors and the other five exceptional factors. The exact
anchor split contains every normalized two-pre-fourth
candidate, including original determinant/leader loss.
Thus no such tableau survives. No cross-phase implicit
hypothesis or late-ghost condition is used.

## 3. Independent universal two-variable projection

Since the old first normalized clock is 1, \(s_1=-1-s_2-s_0\).
The standalone exact symbolic checker takes the resultant of
\(72Q_p\) with \(\mathcal E\) in \(p\), without any specialization,
and checks the identity up to nonzero rational scale:
\[
 s_0^4(-6s_0+6s_2+11)^2(13s_2+28)^2 F_4(s_0,s_2),
\]
where \(F_4\) is the explicit 14-term degree-four polynomial in
**symbolic.py**. This is a compact reusable necessary
projection for a first pre-fourth ghost, not a statement
that any factor is realized. In particular the two linear
factors are not thrown away by this symbolic calculation.

Run **python3 check.py --verified** and
**python3 symbolic.py** with SymPy and python-flint.
**--candidate PATH** permits isolated replay against the
exact exceptional coefficient list. Both source and typed
scalar audit are linked by the manifest. The companion Lean
module checks the monic normalization and the lost-slope
identity over commutative rings; the genuine rooted ingress
and finite norm proof remain mathematical rather than an
end-to-end Lean theorem.
