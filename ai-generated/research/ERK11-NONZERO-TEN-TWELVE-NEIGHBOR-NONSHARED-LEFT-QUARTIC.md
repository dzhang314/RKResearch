# The original-left nonshared shape chart also requires quartic Q

**Scope.** In the ordered all-live seventeen-stage ordinary ERK11 neighboring singleton chart with two half-clock carriers, both seventh boundaries genuinely new, \(q=10,n=12\), both full plateaus, and \(s=c_8=c_9\notin\{0,1,a,d\}\), take the **original-left** nonshared fixed-moment factor \(F_L\) of bidegree \((36,34)\). The actual diagonal, \(K_0\ne0\), and both true \(Q\) endpoint reads are live. The [actual left temporal exit](ERK11-NONZERO-TEN-TWELVE-NEIGHBOR-NONSHARED-LEFT-TEMPORAL-EXIT.md) supplies rank four. The duplicate clock remains the original physical 8/9 duplicate, not a reflected one.

This proves **\(\deg Q=4\)**, exhausting all leading drops on this chart. The degree-four width problem is not excluded by this packet. The arithmetic after the inherited actual geometric guards is characteristic zero. No unrestricted stage bound changes.

## Exact projection from the measured shape

The primitive physical monomial cofactor vectors of the two compensated-temporal systems have zero mutual cross minors, and each has been divided by its full polynomial gcd. They therefore differ by a nonzero rational constant over the unique factorization domain \(\mathbb Q[a,b]\). Thus the primitive coefficients \(q_i\) of the common shape can be used with **actual left** rank four; no right temporal rank is needed. In particular a true leading drop forces \(F_L=q_4=0\), \(q_4\) having bidegree \((34,32)\).

The exact \(b\)-resultant has \(a\)-degree 2275 and factors of degrees and multiplicities
\[
        1^{64},\ 4,\ 8,\ 54,\ 673,\ 4^2,\ 8^2,\ 8^4,\
        12^4,\ 12^4,\ 20^4,\ 60^4,\ 12^5,\ 2^{10},\ 2^{20},\ 8^{110}.
\]
The integer coefficient bound has 12030 bits; 201 qualifying CRT primes near \(2^{60}\) give 12061 modulus bits and a modulus exceeding twice the bound. The bound on the \(a\)-degree before projection is \(36\cdot32+34\cdot34=2308\). In the accelerated modular replay each prime uses \(2309\) distinct \(a\)-values with both \(b\)-degrees preserved. Their ordinary univariate \(b\)-resultants are exactly the evaluations of the same Sylvester determinant. Exact finite-field interpolation recovers that polynomial uniquely by its degree bound. The replay independently compares a full 60-bit modular polynomial to FLINT's stock multivariate resultant. The output norm also matches the earlier stock CRT run.

The linear factor is \(a=0\), forbidden. Every affine candidate occurs in the list regardless of a leading coefficient drop.

## Exact guard saturation and all other fibres

After specializing \(a\) over the indicated irreducible field, the following exact gcds are removed from \(F_L\). Each listed removal is monic of degree one. At the displayed simple \(a\)-place, the remaining \(F_L\) retains its actual \(b\)-degree; its whole residue gcd with \(q_4\) is \(1\). Thus no surviving \(b\) exists. This proof computes the actual local degrees before reducing and does not presume the original \(b\)-leading coefficient stays live.

| \(a\)-factor degree, multiplicity (leading coefficient if needed) | Exact guard removed | Simple \((p,a)\) | Remaining \(b\)-degree |
|---|---|---|---:|
| \(4,1\) | none | \((23,4)\) | 33 |
| \(8,1\) | none | \((19,8)\) | 33 |
| \(4,2\) | \(b\) once | \((19,16)\) | 33 |
| \(8,2\) | \(b\) once | \((17,14)\) | 33 |
| \(8,4\) | \(H\) twice | \((37,12)\) | 32 |
| \(12,4;12251250\) | \(K_0\) twice | \((41,22)\) | 32 |
| \(12,4;948062981250\) | \(H-C_2\) twice | \((29,28)\) | 32 |
| \(12,5\) | \(J_0\) twice | \((37,7)\) | 32 |
| \(2,10\) | none | \((17,7)\) | 31 |
| \(2,20\) | \(b\) three times | \((19,7)\) | 31 |
| \(8,110\) | \(H\) eleven times | \((19,13)\) | 23 |

On degree 20 and 60 the genuine guard root can be **repeated in \(F_L\)**. The replay constructs one exact \(b=r(a)\) in each exact \(a\)-field, using modular rational reconstruction only to find a candidate. It **verifies the polynomial equalities exactly** over \(\mathbb Q[a]/J\): for degree 20 these are \(U(r)=0,(C_2-dH)(r)=0\); for degree 60 they are \(\beta'(r)=0,Z_{\rm aux}(r)=0\). Here \(Z_{\rm aux}\) is the small determinant from the old temporal-loss argument, used only as an auxiliary polynomial to locate a forbidden guard root; \(Z_{\rm aux}=0\) is **not** assumed on rank-four candidates. The replay removes \(b-r\) twice from the exact \(F_L\) by synthetic division, checked in the number field. These exact roots violate \(U\) or \(\beta'\), respectively. The remaining degree-32 \(F_L\)'s retain full local degree at \((29,25)\) and \((23,16)\) respectively, with whole residue gcd \(1\) with \(q_4\). No simple-\(b\) assertion is made at the removed repeated root.

On degree 54 use \(\operatorname{Res}_b(F_L,K_0)\) of degree 210, exactly divisible by the factor. At the simple place \((p,a,b)=(29,23,6)\) the full degree-34 \(F_L\) has whole gcd \(b-6\) with \(q_4\) and also with \(K_0\); its root is simple there. The exact guard-resultant root and any actual width are integral and have the same simple Hensel lift. Thus \(K_0=0\) exactly, impossible.

For the remaining degree 673 factor take \((37,28,7)\), with a simple full-degree \(a\)-place, full \(b\)-degree 34, and **whole** \(b\)-gcd \(b-7\). The literal **left** rank-four matrix has a unit cofactor and measures \(Q\). Both endpoint reads and the inverse sparse basis coordinates used for each first-pool line are units. The own-coordinate \(P_L=(25,15)\), \(P_R=(31,35)\) give the physical mismatch \(25\cdot35+15(31+35)=15\bmod37\). It contradicts the actual first-pool equality. No actual leading loss is inferred merely from the cubic residue; \(q_4=0\) was already the exact projected hypothesis.

All fibre arguments use exact coefficient fields or their simple places with leading-unit integrality, not modular guard zeros in isolation. The deterministic replay uses python-flint 0.9.0 and the adjacent native-FLINT helper in the same folder, with no saved coefficients. The order conditions, true chronology and field-place logic remain mathematical.
