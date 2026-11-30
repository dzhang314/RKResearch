# Original real DIRK14 M6: constant reflected factor and one forward core force a quintic contrast

**Scope.** Real ordinary order-14 width 19, actual full-\(E_{11}\)
\(M_6\) gain \(E_7\to E_8\), \(k=0,z=1\), and actual reflected
cubic \(d\) proportional to the chosen reverse head \(q\).
Normalize \(d=q\). There is no assumption on the forward quartic
head's slope or on the signs of individual weights. We force an
actual grade-five clean contrast with quintic scalar model \(Q\)
and \(Q(0)\ne0\). Up to scale either \(Q\) divides \(D\), or
\(Q=L F\) for a genuine affine \(L\) with \(L(0)\ne0\) and a
quartic divisor \(F\) of \(D\). This is **not** exclusion of those
quintics, any affine reflected factor, or the whole rank.

## 1. From the actual signed product to the polynomial identity

Use the [original M6 exits and numerical spine](../dirk14-m6-original-low-core-exits/README.md).
In particular \(h=A c^2-c^3/3\in U_f\), the one-dimensional
forward invariant core; it is supported on one clock \(\tau\).
Both actual endpoints have \(h=w=0\), and \(q\) has at least
seven raw supported labels. For genuine \(h\), the signed
\(b h\in M_3=\mathbb Rq\) is localized at \(\tau\), so is zero.
Also \(q h\in M_6=q\mathcal P_4\) by the grade-three \(q=d\)
paired with the grade-three \(h\). Its localization forces its
degree-four multiplier to vanish at the at least six other
\(q\)-labels, hence \(qh=0\) pointwise.

If a nonendpoint physical \(i\) has \(b_i=q_i=0\), then its
actual axis lies in \(E_6+\mathbb R e_s\), the annihilator of
\(M_7^0=q\mathcal P_5\). Write it \(P(c)+f+\lambda e_s\),
\(f\in F_6,\ \deg P\le6\). The literal origin gives \(P(0)=0\).
The six paid \(b(1-c)c^j\) pairings for \(0\le j\le5\) give
the fixed positive \(x(1-x)\) Gram applied to \(P/x\), forcing
\(P=0\). The terminal then kills \(\lambda\). Its actual axis
is therefore in \(F_6\), and by locality in \(U_f\). Each
nonzero \(h_i\) is such an axis by the pointwise products above;
hence \(h\) is a nonzero multiple of a single physical mask
\(H\). The head \(w\) vanishes there by orthogonality.
Further \(w_i\ne0\) implies \(q_i\ne0\) at every physical
row: \(bw\in M_6=q\mathcal P_4\), so \(q_i=0\) would
force \(b_i=0\), put that axis in \(U_f\), and contradict
\(w\perp U_f\). The true endpoints already have \(w=0\).

There is an actual nonzero grade-four head \(v=wL(c)\),
\(\deg L\le1\), obtained by subtracting the \(h\) component of
\(Ah\). Indeed the first nonzero forward clock is \(\tau\ne0\)
by the true scalar equations and \(h=\tau^3/6\) there.
At the first distinct nonzero clock \(a\ne\tau\), all earlier
clock inputs are zero or \(\tau\), and every earlier \(\tau\)-row
has the same actual cubic \(\tau^3/6\) by \(C(2)\). Subtract
\(a\) times true \(Ac\) from true \(Ac^2\) at that row: the
total tap \(T\) to earlier \(\tau\)-rows satisfies
\(\tau(\tau-a)T=-a^3/6\). Thus \(Ah\) is nonzero at \(a\).
The genuine grade-four cap after subtracting its core part
gives the claimed \(v\); no degree is traded on a physical pole.

The true signed product \(qv\in M_7^0=q\mathcal P_5\), because
\(q=d\) annihilates \(E_{10}\) and the product of any \(E_6\)
input with \(v\) costs at most ten. Thus \(qv=qQ(c)\) with
\(\deg Q\le5\). In particular \(v=Q(c)\) on every actual
head row by the pointwise support result. The literal terminal
equation there has no core term because the core is the one
mask and \(w\) is zero on it. Multiplying that equation by
\(L\) gives \(LG+SQ=0\) at the at least ten head labels,
including a possible actual \(L\)-pole. Because
\(\deg S\le4\) and \(\deg G=7\), this is the polynomial identity
\[
                                  LG+SQ=0 .
\]
Here \(Q\ne0\) since \(v\ne0\) on an actual head row.
The true contrast
\[
                        R=Q(c)-v-Q(\tau)H
\]
is zero off the physical clean rows, where it equals \(Q(c)\).
Clean clock labels lie in the fixed grid \(\{0,1\}\cup D^{-1}(0)\).
The genuine grade of \(R\) is at most \(\max(4,\deg Q)\).

## 2. All lower degrees and the anchored quintic fail

If \(\deg Q\le4\), the identity implies that \(Q\) is a fixed
divisor of \(G\) of degree 3 or 4, or an affine factor times
a fixed cubic divisor of \(G\). Indeed when \(L\) is constant
the degree is at least \(7-4=3\); otherwise it is at least
\(8-4=4\) and \(Q\mid LG\). The [true grade-four first-clean gate](../dirk14-m6-original-low-core-exits/README.md)
excludes all these model types. Hence \(\deg Q=5\).

Suppose \(Q(0)=0\). If \(Q\mid G\), then it is \(x\) times a
fixed quartic divisor of \(D\). Otherwise \(Q=LF\) with \(L\)
genuinely affine and \(F\) a quartic divisor of \(G\).
In this nonfixed case \(F(0)=0\): if \(F(0)\ne0\) then the
only way \(Q(0)=0\) is that \(L\) is proportional to \(x\),
whence \(Q\mid G\) after all.

There is a proper physical supported clean row: if not,
\(C(C-I)R\) is true literal zero through grade seven, with
nonzero scalar profile contrary to the anchored separation.
At the first such row \(a\), \(R\) is zero on the entire
earlier prefix because \(Q(0)=0\) and the only clean clock-1 row
is the literal last stage. The true commutator on \(R\) costs
seven, is zero at that clean row, and reads the negative
diagonal square times \(R_a\); its diagonal is zero.
The actual primitives of both \(R,CR\) then vanish at \(a\)
and have **exact** scalar values there, because their pure
errors cost only grades six and seven. Thus
\[
                          JQ(a)=J[xQ](a)=0.
\]
For a fixed \(Q=x F_4\), the first equation already fails
for every proper \(D\)-root \(a\) not in \(Q\). For
\(Q=(x-\rho)F\) with \(F=x F_3\) a fixed quartic, the two
equations force
\[
                 JF(a) J[x^2F](a)-J[xF](a)^2=0,
\]
also impossible. The exact products of the 30 fixed reads and
60 determinants are respectively 708 and 207 at split prime
1237, and 43408 and 68561 at split prime 202751; the replay
also evaluates the cleared products independently.
Products over all assignments are symmetric in the six fixed
roots of \(D\), algebraic integral at those places after
inverting the leading coefficient and primitive denominators.
No unknown parameter or tableau row is reduced mod a prime.

It follows that \(Q(0)\ne0\). If \(Q\mid G\), it is a fixed
quintic divisor of \(D\). Otherwise it is \(L F\) with
\(F\mid D,\ \deg F=4,\ L(0)\ne0\) genuinely affine.
Their actual clean support has at most one or two proper
labels, respectively, plus the endpoints. At each nonzero
profile grid value the clean row is actually present and
its ordinary weight is the usual positive Lobatto mass:
the true \(b R c^j\) moments identify the pooled contrast
by interpolation against the fixed exact Lobatto rule,
adequately through degree \(j=7\); \(B_\infty=\mathbb R^{19}\)
and its local trace \(1,w,U_f\) allow at most one physical
clean row per clock. This is a necessary geometry; the
first unanchored refund does not apply when \(Q(0)\ne0\).

## Verification

    python3 -B verify_inputs.py --repo /path/to/RKResearch
    python3 -B replay.py
    lean -j1 ConstantReflectionQuintic.lean
    sha256sum -c SHA256SUMS

The stock module checks the fixed residue products by kernel
decision. It does not formalize the signed product/flag theory
or claim an unrestricted stage bound.
