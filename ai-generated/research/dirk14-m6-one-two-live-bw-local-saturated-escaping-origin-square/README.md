# Real DIRK14 M6 (1,2): the literal origin kills the saturated local second quotient whenever it is canceled

**Exact scope.** Original real ordinary width 19, order 14,
lower triangular RK, full \(E_{11}\), actual \(M_6\) double
gain \(E_7\to E_8\), actual \((k,z)=(1,2)\), live numerical
\(q,bw\) pools, actual local nonzero \(d\), \(f_5=4\), and
an actual escaping fourth head \(X=w+u_X\in F_4\).
Use the [paid signed-square precursor](../dirk14-m6-one-two-live-bw-local-saturated-escaping-signed-square/README.md),
which earns the identity \(G L_r U+S V_2=\lambda_0 K\).
If \(0\in J=\gcd(G,S)\), its scalar quotient
\(\lambda_0\) is zero, including when numeric zero
has headed repeats. Thus the precursor's exact
head-count and proper-clean restriction applies.
A nonzero quotient can occur only if the optional
headless \(q\)-live \(a\) is numeric zero and every
\(J\)-root is headed. This is not an exclusion
of the whole local escaping chart or width 19.

## 1. Keep the actual origin class and the two nonzero Gram slots

If numeric zero is unheaded and \(0\in J\), the
precursor already gives \(\lambda_0=0\).
Assume it is headed and \(0\in J\).
The local cubic is an opposite pair since
\(f_5=4\), so \(V=\operatorname{Ann}U_r\) is
an actual class algebra, including on numeric
zero if that is the reverse-core clock. The
class of the literal origin first row has
\(w=0,\ U_f=0,\ X=0\), by its true marked
origin profile. It need not be a singleton.

At this fixed formal head,
\[
 \det B_0(1,w)=\beta_0 R(0)\mu_{qw}(0)
\]
for the original two-by-two Gram matrix
on \(1,w\), using the
[all-head-count profile](../dirk14-m6-one-two-live-bw-all-head-count-profiles/README.md).
The measure \(\beta\) is the fixed positive
Lobatto measure and \(\mu_{qw}(0)\ne0\).
If \(R(0)\ne0\), this local form has rank
two and its radical is exactly the local
\(U_f\), by the full local dimension and
the true \(bU_f\subset U_r\) inclusion.
In the actual class-indicator basis the
form is diagonal with ordinary net masses.
Thus the class of the literal origin must
itself be ordinary-live: its indicator
would otherwise be radical, but its value
at the first row is one whereas \(U_f\)
vanishes there. Exactly one other class
is ordinary-live. On it \(U_f=0\) by
the actual class pairing, and \(X=w\).
Its \(w\) cannot vanish because the head
norm \(B_0(w,w)\) is nonzero.

Let \(\mathfrak r=q L_r(c)\) be the true
grade-four reverse head and write the
ordinary multiplier \(R=\lambda_r L_r\).
The actual \(bX-\lambda_r\mathfrak r\in U_r\)
implies on each class
\(b_C X_C=\lambda_r\mathfrak r_C\).
Thus only the one other live class
contributes any \(\mathfrak r\) pool.
The nonzero actual first head read on
that class gives its measured amplitude
\[
       X_C=w_C=\frac{B_0(w,w)}{B_0(1,w)}
                         =-\frac{f(0)}{u(0)} .
\]
In particular \(u(0)\ne0\), paid before
that denominator is used. Therefore
\(\mu_{\mathfrak r X^2}(0)=(-f(0)/u(0))\,
\mu_{\mathfrak r X}(0)\). The class proof
never assumes the values on any additional
\(b\)-silent physical raws.

If \(R(0)=0\), the proportional \(L_r(0)=0\)
makes both true \(\mathfrak r X\) and
\(\mathfrak r X^2\) pools zero at this
head. No ordinary-live class is needed
in this case.

## 2. Cancel at the polynomial level, not by a vanishing terminal factor

In either case the established head
denominator \(K'(0)\ne0\) shows
\[
                       f(0)L_r(0)U(0)+u(0)V_2(0)=0 .
\]
This statement is the canceled local
identity; it is stronger than merely
evaluating \(G,S\) at their common zero.
Indeed \(J(fL_r U+uV_2)=\lambda_0 K\)
as polynomials. Differentiate at zero,
where \(J(0)=K(0)=0\) and the canceled
left-hand factor vanishes, to get
\(\lambda_0 K'(0)=0\).
Thus \(\lambda_0=0\), without assuming
any other \(J\)-root is headed.

The original all-count formal ledger says
the nonterminal formal labels are exactly
the \(J\)-roots and the optional headless
\(q\)-live \(a\). Since the origin is
always formal, \(0\notin J\) forces
\(a=0\). Also a nonzero quotient required
every \(J\)-root to be headed by the
precursor. This leaves that explicit
headless-origin case separate. Whenever
the quotient vanishes, the precursor
gives \(h=2,m=13\) or \(h=3,m=12\), no
optional \(a\), and at \(h=3\) one
headed proper \(J\)-pole of \(R\).
Thus e.g. an optional \(a\ne0\) is
impossible in this saturated escaping
local branch.

## Replay

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~

Both modes re-run the signed-square precursor
and its pinned fixed arithmetic, with the
literal-origin rank calculation above as
mathematical proof. No Lean run is used.
