# Equal-cofactor reciprocal-cubic eighth fails the original old orientation

This excludes the **separated, zero-self, equal-cofactor eighth**
of the [reciprocal-cubic chart](../dirk14-diffuse-d2-reciprocal-cubic-eight/README.md)
when the original two-copy old Jacobi restore orientation is retained.
It is different from the strictly real moment obstruction for the
[nonzero-discrepancy eighth](../dirk14-diffuse-d2-reciprocal-cubic-scalar-cap/README.md).
Here the scalar equations by themselves do produce three real kernels,
each with five distinct real remaining proper nodes. The failure is
their **actual old orientation test**, not a lack of any scalar sites.
No claim about different old restorations, repeated clocks, vanishing
physical weights, other cofactor charts, or general real width is made.

## Exact scalar kernel

Work in the physical reflected coordinate \(X\), on \([0,1]\).
Let \(\Phi=X^6+aX^5+bX^4+cX^3+\cdots\) be the hull of the six
initial proper contacts and let \(y\ne0\) be the distinct seventh,
so the matched proper hull is \(S_7=(X-y)\Phi\).
The actual equal-cofactor branch requires \(c_i\) to be a common
nonzero multiple of \(X_i/M(X_i)\) at all seven, with \(M\) monic
cubic, a live denominator there, and zero true normalized self at
the new row. The original chronological quotient conditions yield
\([X^2]M=a+4y\) and, after substituting that relation into their
triangular coefficients,
\[
          M=X^3+(a+4y)X^2+(b+4ay+10y^2)X
                      +(c+4by+10ay^2+20y^3).
\]
These relations are homogeneous under nonzero scaling of the clock,
so they hold in this physical coordinate as written. In particular
\[
               \frac{M(X)}{S_7(X)}
                   =\frac{X}{(X-y)^5}+O(X^{-8})
              \qquad\text{at infinity}.
\]
The replay verifies this as an exact four-coefficient cancellation.

For fourteen distinct scalar sites an exact degree-thirteen rule
must take the unique cardinal weights, including with signed
weights. Put \(L=S_7R_7\), \(R_7=XQ_6\) monic.
Here the origin \(0\), the actual old weighted endpoint \(1\), and
both remaining old distinguished sites belong to \(R_7\), not to
the seven matched proper sites. The cofactor equalities give
\(I_i=\Theta M(X_i)\) for the seven physical cardinal
integrals \(I_i=\int_0^1 L/(X-X_i)\), with \(\Theta\ne0\).
Lagrange interpolation and the preceding expansion give
\[
 \int_0^1 R_7 p
   =\Theta\sum_i\frac{M(X_i)p(X_i)}{S_7'(X_i)}
   =\Theta[X^{-1}]\frac{M(X)p(X)}{S_7(X)}
   =\frac{\Theta}{24}(Xp)^{(4)}(y)
       \qquad(p\in P_6).
\]
Polynomial portions of the first rational expression do not
contribute a negative Laurent coefficient. The error cannot
contribute either, since \(\deg p\le6\).

For monic \(J_j\) for the positive weight \(X\,dX\), set
\(h_j=\int XJ_j^2\). The unique polynomial satisfying all seven
conditions for fixed \(\Theta,y\) is \(Q_6=\Theta K_y\), where
\[
            K_y(X)=\sum_{j=0}^6
                    \frac{(XJ_j)^{(4)}(y)J_j(X)}{24h_j}.
\]
The true old endpoint \(1\) forces \(K_y(1)=0\), and exact expansion
gives
\[
                    K_y(1)=9240(91y^3-117y^2+45y-5).
\]
The three real roots lie in disjoint intervals about
\(0.19491507,\ 0.42062605,\ 0.67017317\). For all three the degree-six
coefficient of \(K_y\) is live (enclosed strictly, allowing monic
normalization). The quotient \(K_y/(X-1)\) has five distinct simple
real roots, all in \((0,1)\), disjoint from their respective \(y\).
The checker isolates them uniformly on the certified \(y\)-intervals.
These account for every real scalar candidate of this kernel test.
This does not construct a literal equal-cofactor prefix.

## All original old orientations fail

Use the canonical old
[Jacobi orientation](../dirk14-null-restore-projected-budget/README.md#a-genuinely-moving-old-control-not-a-change-of-late-receive-orientation-alone).
In its literal variables, the old weighted proper site is
\(X_b=1-s\) and the first-forward null slot is \(X_*=1-a_{\rm old}s\).
Therefore both \(X_b,X_*\) must be ordered, distinct choices from
the five remaining roots for each kernel. For **each** of the
twenty choices, set \(s=1-X_b\) and
\(a_{\rm old}=(1-X_*)/(1-X_b)\). Both divisions are live and no
numerical ordering of these physical slots is imposed.

The original old residual is
\[
       \lambda_{a_{\rm old}}I_1(s)-\lambda_1 I_{a_{\rm old}}(s),
       \qquad
       I_d(s)=\int_0^d G_6(1-s t)\,dt ,
\]
where \(G_6\) is the monic degree-six Jacobi polynomial for \(X^2\),
\(\lambda_1=(7a_{\rm old}^2-7a_{\rm old}+2)/210\) and
\(\lambda_{a_{\rm old}}=a_{\rm old}^5
(2a_{\rm old}^2-7a_{\rm old}+7)/210\).
The replay uses this **undivided original** test (no division by
either Jacobi foot), exact rational coefficients and outward
arithmetic. All sixty signed residuals are strictly nonzero;
the smallest absolute enclosure is still \(>10^{-9}\).
This disproves the old orientation for every eligible ordered
root placement, not just the older fixed \(a_{\rm old}=2,s=1/3\).

The previous nonzero-discrepancy scalar cap and this equal branch
leave no separated eighth in this reciprocal-cubic cofactor
chart with that actual old Jacobi orientation and its stated
grade conditions. A different old Jacobi premise or a different
cofactor law remains outside.

Requires Python 3, SymPy and python-flint. The two cited predecessor
manifests are pinned for orientation and chronology.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 python3 -B replay.py | diff -u expected.txt -
