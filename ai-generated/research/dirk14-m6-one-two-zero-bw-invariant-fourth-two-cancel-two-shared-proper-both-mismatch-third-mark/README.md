# Real DIRK14 M6 (1,2): independent fourth reverse debut leaves at most one late exterior head

**Exact scope.** All original flags, width, field, both-proper
\(h=e=2\), actual \(\theta\)-distinct both-mismatch, shared sixth
inverse proper pivot, and the raw degree-five guard are those of
the [second-mark proof](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-proper-both-mismatch-second-mark/README.md).
Write \(i_\rho<i_\tau<i_\upsilon\) in forward physical order
for the sixth, fifth and fourth inverse proper weighted
debuts with the same permitted **degree-six** test weights.
The fourth inverse debut proof below does not use these shifted
weights. If the three earlier inverse proper marks are available
for the literal same-clock ratios described in §2, then at most
**one** exterior head retains its true later signed comparison
at the fourth inverse proper weighted debut. The extra ratio
guard is automatic unless \(\theta\) is one of these three
fixed marks. This is a chronology reduction, not a full
two-mismatch exclusion or an improved stage bound.

## 1. A true degree-four input without any reverse-core shift

Keep the parent's \(P_4\) and \(J_4\). Put
\[
 P_3=P_4/(x-\upsilon),\qquad p_3(x)=(1-x)P_3(x),\qquad
 J_3(x)=\int_x^1(1-y)P_3(y)\,dy .
\]
The three roots of \(P_3\) are exactly the first three
inverse proper weighted marks. Working in true inverse
order with \(Y=1-C\), use the **original** \(v\) and the
polynomial \(p_3(1-y)\) of degree four. Its sign relative
to the monic marked polynomial is immaterial because the
discrepancy is linear in the input. This original source
is zero on every raw strictly later forward than
\(i_\upsilon\). At fixed proper clocks this follows by
the marked roots and the definition of latest forward
ordinary-live representatives for the inverse debuts.
At numeric one \(p_3(1)=0\), and the literal origin is
first forward. At \(\theta\) off the proper grid the
parent's raw guard suffices: if numeric one it remains
a root, and otherwise \(p_4(\theta)\ne0\), so all original
\(b\)-live raws at \(\theta\) lie at or before \(i_\tau\),
hence before \(i_\upsilon\). No shifted ordinary input or
\(N\ell\) advance is charged to this grade.

The actual \(M_5=dP_2\) discrepancy is therefore
\[
               bJ_3+dV_2=0,\qquad \deg V_2\le2
\]
on the strict later physical prefix. Here there is **no**
\(\ell\) term. Retained later exterior roots are defined
by the genuine physical tests of the parent: a later actual
head outside \(\theta\), or later nonproportional
restrictions of \(d,\ell\) at a headed \(\theta\).
Every such root remains later in the parent degree-five cut
as well. At a headed nongrid \(\theta\) the later original
\(b\) entries are zero by the raw guard just checked.
At numeric one the primitive \(J_3(1)=0\). Thus each retained
later exterior is a root of \(V_2\) and of the parent's
true \(V_3\). No physical use of the ordinary covector
is replaced by a statement about its numerical pools.

## 2. Exact ratio on three actual fixed marks

At each of the three \(P_3\)-roots \(t\), require an actual
linear read supported on its raws lying strictly later
forward than \(i_\upsilon\), with zero \(\ell\) read and
nonzero \(b\) read. This is automatic off \(\theta\), where
the literal clean row gives \(\beta_t\ne0\). If \(t=\theta\)
it is sufficient, for example, that the later original
\(b\) restriction not be a scalar multiple of the later
\(\ell\) restriction. The degree-four comparison pays that
this read on \(d\) is nonzero, since \(J_3(t)\ne0\).
It is the **same actual read** in the degree-five
comparison, since its support is also strictly after
\(i_\tau\). Cancelling the true \(d,b\) values yields
\[
                    \frac{V_3(t)}{V_2(t)}
                         = \frac{J_4(t)}{J_3(t)}
\]
at all three fixed marks. Their primitive denominators are
nonzero in the finite check.

If there were two retained later exterior clocks, their
monic quadratic would divide both \(V_2\) and \(V_3\).
The two nonzero true polynomials would then have affine
ratio on all three marks; the denominator after ordinary
exact division is constant, and the original denominators
at the marks are nonzero. This contradicts the exact
three-by-three determinant in §3. Three or more retained
roots are already ruled out by the degree-two cap and
nonzero \(V_2\). Thus at most one remains.

## 3. Fixed split checks and characteristic zero

The two independent arithmetic modes check all 120 ordered
distinct triples \((\rho,\tau,\upsilon)\) of the six fixed
proper roots. For their three complementary marks the
undivided determinant has columns \(J_3,\ xJ_3,\ J_4\).
One mode uses the top coefficient of the interpolant of
\(J_4/J_3\) times the Vandermonde and denominator product;
the other uses a rational alternating determinant. The
monic degree-six fixed hull is integral with distinct and
fully split reductions at each of the three verified
primes. All primitive and interpolation denominators are
units and the determinant products are nonzero there, so
the fixed characteristic-zero determinants are nonzero.
The exploratory prime 1361 is not used because its
primitive denominator guard fails. This is no claim of
zero in the original real field. No unknown tableau data
are reduced.

~~~sh
bash replay.sh
bash replay.sh direct
sha256sum -c SHA256SUMS
~~~

The two modes verify the two exact direct pins and rerun
the charged second-mark proof as well as all new 120 fixed
determinants. No compiler is used.
