# One affine head cannot vanish at both chronological origins

**Theorem (real, scoped).** Consider the original ordinary real lower triangular 20-stage Runge–Kutta tableau of order fourteen with actual \((e_6,e_7,e_{11})=(13,14,19)\), two-dimensional invariant adjoint core \(U_r\), and nonzero ordinary weighted moving coupling. If \(U_r\subset M_4\), then \(\dim M_4=3\) is impossible. This holds for either possible fifth adjoint rank, and does not assume a terminal clock, raw mask pattern, signs, or distinct physical clocks. Cases with \(U_r\not\subset M_4\) or with \(\dim M_4=4\) are outside the theorem. It does not tighten the unrestricted real stage interval 20–21.

Grade is rooted tree size minus one. Write \(E_j,F_j\) for original numerical and pure spaces, \(M_j=\operatorname{Ann}E_{13-j}\), \(C\) for the original diagonal clock, and \(B=\operatorname{diag}(\mathbf b)\). The forward invariant pure core is \(U_f\).

## 1. Earn the actual invariant third adjoint

The [true weighted bands](../dirk14-width-twenty-unmarked-forward-core-weighted-coupling/README.md) at reverse rank two give \(M_6/U_r=\boldsymbol\eta\mathcal P_3(C)\) and \(M_7/U_r=\boldsymbol\eta\mathcal P_4(C)\), at at least six effective numerical labels. A true \(M_3\) moving numerator would have degree zero: a larger degree advances by at most three genuine clock powers to degree four while still in \(M_6/U_r\), impossible. A nonzero \(M_3\) moving numerator would therefore give **two** independent moving directions in \(M_4/U_r\) by multiplying by the clock once. Since \(U_r\subset M_4\) is assumed and \(\dim M_4=3\), there is only one available moving direction. Thus \(M_3\subset U_r\), and strict ranks from the one-dimensional \(M_2\) give \(M_3=U_r\).

The [actual coupling theorem](../dirk14-width-twenty-unmarked-forward-core-weighted-coupling/README.md#2-weighted-multiplication-is-either-pure-core-or-injective-on-the-head) gives \(2\le z_f=\dim U_f\le3\), and the nonzero moving multiplier has degree at most \(z_f-2\). The genuine graded pairings used below are \(BF_3\subset M_3\) and \(BF_4\subset M_4\): a pure forward factor has zero scalar profile, so its ordinary output paired with actual \(E_{10}\) or \(E_9\), respectively, is zero. Also \(B U_f\subset U_r\) and the weighted head map is injective modulo those cores.

## 2. Both chronological tests are genuinely cubic rank-one tests

On the reverse side, project the full \(U_r=M_3\) causally by its earliest same-clock pivots in reversed physical order. Write \(Y=I-C\), \(N\) for the reversed transpose, and \(\pi_r,E_r,Q_r=I-E_r\pi_r,N_r=\pi_rNE_r,X_r,\mathbf v_r=\pi_r\mathbf b\) for the usual reduction, reinsertion, correction projector, causal operator, retained clock, and scalar base. Summation retains the original moments: \(\pi_r\) commutes with clock evaluation and every local part of \(U_r\) has zero sum; reflection preserves \(\int_0^1 P\). For every \(\deg P\le3\), the actual original scalar primitive error is in \(M_4\), and the correction is projected from \(NU_r=NM_3\subset M_4\). Thus the projected cubic error is in the constant line \(\pi_r M_4\).

The corresponding forward test, when \(F_3=U_f\) and \(\dim F_4=3\), projects the full \(U_f=F_3\) causally in original forward order. Write \(\pi_f,E_f,Q_f=I-E_f\pi_f,A_f=\pi_fAE_f,X_f,\mathbf v_f=\pi_f\mathbf1\). Its scalar functional is \(\ell_f=\mathbf b^{\mathsf T}E_f\), not summation. For all scalar \(P\) in the retained moment budget,
\[
        \ell_f(\mathbf v_f\odot P(X_f))
          =\mathbf b^{\mathsf T}(I-Q_f)P(\mathbf c)=\int_0^1P(x)\,dx,
\]
since the correction is pure. The true cubic primitive error is in \(F_4\), and the correction projects from \(A U_f=AF_3\subset F_4\). Its projected range on all degree-three polynomials is the constant line \(\pi_f F_4\).

For either of these tests choose the first two distinct nonzero **base-live** labels \(a,b\): first actual retained rows with the respective label and \(v_i\ne0\) in that projection's physical order. Exact positive square moments guarantee two such labels. If no actual base-live origin precedes the second witness, the two-dimensional unanchored space \((x-a)(x-b)\mathcal P_1\) must have a nonzero member in the rank-one error kernel. Its input and output are zero through the second witness, contradicting the [unanchored integration determinant](../dirk14-width-twenty-rank-nineteen-reverse-core-four-exclusion/README.md). Thus a base-live origin occurs before the second witness. The generator of the constant error line must be zero at **each** such row: otherwise the single cubic \(P=x(x-a)(x-b)\) kills its multiplier there, because the whole input prefix through the second witness vanishes and \(JP(0)=0\). It would give both \(JP(a)=a^3(2b-a)/12=0\) and \(JP(b)=b^3(2a-b)/12=0\), impossible at distinct nonzero \(a,b\). This is the [anchored cubic gate](../dirk14-width-twenty-rank-nineteen-fourth-pure-rank-rank-seventeen-exclusion/README.md) and does not rely on a Gaussian weighted rule.

## 3. Transfer the true head, without transferring any physical prefixes

If \(z_f=3\), the true forward degree cap at grade four confines its moving quotient to constants. There is a genuine head representative \(\mathbf w\in F_4\): if \(f_4=4\) this follows by dimension, while if \(f_4=3\) the [forward invariant-fourth exclusion](../dirk14-width-twenty-forward-invariant-fourth-exclusion/README.md) prevents \(F_4=U_f\). Thus the actual \(B\mathbf w\in M_4\) is nonzero modulo \(U_r\) and spans the reverse projected error line. Write \(L_7(\mathbf c)=\mathbf u+\mathbf wS(\mathbf c)\) in the true grade-seven space. Since \(B\mathbf u\in U_r\), at every retained reflected origin \(o\) (original \(c=1\)) the exact weighted identity gives
\[
                        (v_r)_o=S(1)(\pi_rB\mathbf w)_o .
\]
Every reverse base-live origin has nonzero error-line entry. This contradicts §2.

If \(z_f=2\), the nonzero weighted multiplier is a **constant**. Since \(BF_3\subset M_3=U_r\) and its true moving map is injective modulo \(U_f\), \(F_3\subset U_f\). Both dimensions are two, so \(F_3=U_f\). Also \(BF_4\subset M_4\) implies its forward moving quotient has dimension at most one; strictness gives \(f_4=3\). The forward band degree cap at grade four is \(3-z_f=1\) (advance twice to the checked grade-six band), so
\[
                          F_4=U_f+\mathbb R\bigl(\mathbf w\odot L(\mathbf c)\bigr)
\]
for a genuine nonzero affine-or-constant polynomial \(L\). Here the pure vector \(\mathbf w\odot L(\mathbf c)\) is actually in \(F_4\) because any class representative differs by an element of \(U_f\subset F_4\).

Apply the forward test. At an actual forward base-live origin \(o\) before its second proper witness, the projected Legendre identity gives
\(L_7(0)(v_f)_o=(\pi_f\mathbf w)_o S(0)\), so \((\pi_f\mathbf w)_o\ne0\). Its true error line is generated by \(\pi_f\mathbf w\odot L(X_f)\). The origin condition from §2 forces \(L(0)=0\).

Apply the independent reverse test. The true \(B(\mathbf w\odot L(\mathbf c))\in M_4\) has nonzero moving class; its projection generates \(\pi_r M_4\). At each retained reflected origin, the weighted Legendre identity again gives \((v_r)_o=S(1)(\pi_rB\mathbf w)_o\). In particular \((\pi_rB\mathbf w)_o\ne0\) at the necessary base-live origin. The reverse error-line value there is \(L(1)(\pi_rB\mathbf w)_o\). The reverse origin condition forces \(L(1)=0\). A nonzero polynomial of degree at most one cannot vanish at both endpoints.

The two earliest-origin events belong to their own actual causal projections; no claim that one physical row carries both events, or that their chronologies coincide, is used.

## Replay

Both exact modes pin the earlier moment-projection and cubic arguments, and check the independent affine endpoint constraints. This is a written real scoped proof, not a Lean-native whole-tableau theorem.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
