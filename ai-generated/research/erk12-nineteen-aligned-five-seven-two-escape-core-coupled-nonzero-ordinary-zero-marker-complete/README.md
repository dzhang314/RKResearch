# Complete dispatch of the genuinely coupled zero terminal marker

**Theorem.** No real strict nineteen-stage ordinary order-twelve tableau satisfies the aligned full-spread two-escape multiclock core hypotheses, \(Bv=hP_1(c)\ne0\), \(\lambda\mu\ne0\), and \(N_1=0\). Here alignment means \(bA=b(I-C)\), full spread means \(F_6=F_5+CF_5\) with \((f_5,f_6)=(5,7)\), and two escape means \(\dim(W+WC)=7\) for \(W=\operatorname{Ann}E_6\). “Core” refers to the actual invariant quadratic line and escaping cubic in the linked core theorem. The unrestricted real ERK12 stage interval remains **19–20**. This is an exact proof dispatcher, not a native Lean certificate or an exclusion of any nonzero terminal marker.

Let \(a=c_4=c_5=2c_3\ne0\). The [actual core theorem](../erk12-nineteen-aligned-five-seven-two-escape-core-cubic/README.md) gives \(d=d_2e_2,\ v_4\ne v_5\) and the true marker \(F(c)-e_{19}=\alpha d+vM_3(c)\), where \(F=XD_5\). Reading at 4 and 5 gives \(M_3(a)=F(a)=0\). If \(M_3\) were the zero polynomial, reading at 3 would give \(F(a/2)=0\), impossible: the replay computes \(\gcd(D_5(X),F(X/2))=1\) exactly over \(\mathbb Q\). Thus the common root set is nonempty and has at most three elements, since \(M_3\) is nonzero of degree at most three. In particular it includes \(a\) even if its other factors are nonreal or repeated.

First, if \(P_1(a)=0\), apply the [separate first-repeat-root theorem](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-zero-marker-first-repeat-root-exit/README.md), which includes its own ordinary-zero peer and physical inlet analysis. No assumption about the \(h\)-status of the origin, or result that assumes \(P_1(a)\ne0\), is used for that branch.

For \(P_1(a)\ne0\), the remaining branches are disjoint:

| Distinct common roots of \(M_3,F\) | Scope | Exact exclusion |
|---|---|---|
| 1 | Only \(a\), including all remaining multiplicities and nonfixed factors | [One shared root](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-zero-marker-one-shared-complete/README.md), with the [append-only saturation audit](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-zero-marker-one-nonfixed-primitive-exit-saturation-audit/README.md) of the one-nonfixed-factor prerequisite |
| 2 | Both nonzero | [Two nonorigin shared roots](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-zero-marker-two-nonorigin-shared-complete/README.md) |
| 2 | One is the numerical origin | [Two shared including origin](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-zero-marker-shared-origin-complete/README.md), joining the active-literal, silent-fixed and silent-extra-factor cases |
| 3 | All nonzero | [Three nonorigin shared roots](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-zero-marker-three-nonorigin-shared-complete/README.md) |
| 3 | It includes 0 and the literal origin is \(h\)-silent | [Silent literal origin](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-zero-marker-three-shared-silent-origin-complete/README.md) |
| 3 | It includes 0 and the literal origin is \(h\)-active | [Active literal origin](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-zero-marker-three-shared-active-origin-complete/README.md) |

The numerical origin as a root of the marker and the literal origin as a physical stage are different distinctions. The silent-origin proofs use the actual lower origin alias, not a zero cubic assumption at extra numerical origin sites. The active-origin proofs earn \(P_1(0)=R_3(0)=0\) from the actual row products, and the separate chronological origin guards before applying a nonzero regular profile. Where used, the paid inlet is the original strict tableau: its singleton stage-2 tap and old-clock guards are earned, and substituting an affine column within a pair only changes the compensated linear basis. Distinct, repeated and shared clocks are treated as the individual certificates state, not assumed interchangeable. The exact statements and corrected arithmetic of these pinned proofs supply every leaf of the dispatcher.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
