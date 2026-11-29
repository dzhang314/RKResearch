# A common nonorigin denominator root costs a physical repeat

Consider the [cyclic adjacent two-ghost chart](../ERK10-ADJACENT-INVISIBLE-KRYLOV-TERMINAL.md) for a strictly explicit, fourteen-stage rooted order-ten tableau over a characteristic-zero field. The *only* zero output weights are at physical stages 2 and 3, whose quadratic defects are nonzero and clocks distinct; all live stages are quadratic-exact. Work in the cyclic alternative for the rank-two live projection of the original grade-four pure room. No positivity, clock order, or full order of the live transpose is assumed.

Let \(q\) count the distinct clocks where the live pure profile \(p\) is nonzero, and let \(Q\ne0\) be the terminal polynomial of degree at most two from that chart. Set
\[
 L(X)=42X^4-84X^3+56X^2-14X+1,\qquad H(X)=X L(X).
\]
If \(k\) counts the **distinct common roots of \(L,Q\)** in a splitting field, then
\[
                              q+k\le10.
\]
Each such root is an actual clock, even if first identified in an extension. It requires at least **two \(p\)-active live rows** at that clock, and a nonzero literal transfer from the clock back to itself. If exactly two nonterminal live rows have this clock, their amplitudes are unequal and their directed tap is specified below. Distinct common nonorigin roots require taps in **both clock directions**, at chronological occurrences permitting each direction; this does not mean a cycle between a single pair of physical rows.

* At **ten labels**, any shared nonorigin root is impossible. Constant \(Q\), coprime \(Q,H\), or a shared origin alone are not excluded.
* At **nine labels**, two shared nonorigin roots are impossible. With one, all ten middle live rows are \(p\)-active: exactly one unequal pair at the common root and eight singleton clocks. This holds for either degree of nonconstant \(Q\), including when the common root is double in \(Q\).
* At **eight labels**, the earlier chart proves that \(Q\) is quadratic and divides \(H\). If both its roots are nonzero, only **two unequal pairs on those exact roots** and six singleton clocks remain. The pair intervals overlap: neither pair can lie wholly before the other. If one root is zero, only the other is forced to spend a repeat by this argument. The common roots must split over the tableau field.

These are eliminations of subcharts, not an exclusion of the entire adjacent or zero-weight case. The real ERK10 interval stays **14–15**.

## 1. A genuine grade-four cardinal mask

The cited chart pays \(e_2,e_3\) separately as original pure grade-three vectors. The vectors \(p,Cp\) are both genuine original pure vectors of grade at most four and vanish at both ghosts and both endpoints. The original pure grade-five room is
\[
 F_5=\langle e_2,e_3\rangle+p\,\mathcal P_{\le2}(c).
\]
The terminal row is point-exact through grade five, its weight is \(1/30\), its clock is 1, and \(H(c_i)=Q(c_i)p_i\) on **every** nonterminal live row. These are genuine stage-vector facts, not consequences of scalar quadrature alone.

For a common root \(a\) of \(H,Q\), set
\[
 h_a(X)=H(X)/(X-a),\qquad t_a(X)=Q(X)/(X-a),\qquad
 K_a=h_a(c)-t_a(c)p-h_a(c_2)e_2-h_a(c_3)e_3 .
\]
No physical clock gap is inverted. Since \(h_a\) is quartic and \(t_a\) at most affine, \(K_a\) is a genuine grade-four vector with model \(h_a\), **not grade five**. Its support is contained in the nonterminal live \(a\)-fibre and stage 14. It is zero at both ghosts and \(K_{a,14}=1/(1-a)\). At a nonterminal live row of clock \(a\) its value is \(H'(a)-Q'(a)p_i\), including when \(Q'(a)=0\).

Let \(I_a=\{i<14:b_i\ne0,\ c_i=a\}\), \(U_a=\sum_{i\in I_a} b_i K_{a,i}\), and \(Jf(v)=\int_0^v f(x)\,dx\), the formal polynomial primitive. Two paid scalar tests yield
\[
 U_a=J h_a(1)-\frac{1}{30(1-a)},\qquad
 \sum_{i\in I_a}b_i K_{a,i}p_i=0.
\]
The latter is the actual grade-eight pairing with the pure \(p\), whose terminal value is zero. The inverse identity below gives \(30(1-a)^2 H'(a)U_a=1\), so \(U_a\ne0\). Also, for some polynomial \(S_a\) of degree at most two, the original grade-five lift gives
\[
            (AK_a)_i=J h_a(c_i)+p_i S_a(c_i)\qquad(i\ \mathrm{live}).
\]
This uses the literal \(F_5\); an interpolated amplitude model would not suffice.

## 2. Literal self- and cross-taps

Take a common root \(u\) (possibly zero) and a common **nonzero** root \(v\), so \(L(v)=0\). Multiply the preceding lift for \(AK_u\) by \(b_iK_{v,i}\) on \(I_v\) and sum. The slope term drops by the paid pairing. By strictness, support of \(K_u\), and the last physical position of 14, the resulting exact identity is
\[
 \sum_{i\in I_v}\ \sum_{\substack{j\in I_u\\j<i}}
      b_i K_{v,i} A_{ij} K_{u,j}
                         = U_v J h_u(v)\ne0.                     \tag{1}
\]
The scalar nonvanishing includes \(u=v\). Thus a nonzero literal tap with both masks nonzero occurs from the indicated earlier fibre to the later one. If both roots are nonzero, interchanging \(u,v\) forces the other direction. No reverse order condition was used.

For the repetition count, let \(a\) be the first row in \(I_v\) with \(K_{v,a}\ne0\), which exists because \(U_v\ne0\). The actual \(AK_v\) is zero there by causality. Since \(Jh_v(v)\ne0\), the grade-five lift forces \(p_a\ne0\). Its single nonzero contribution \(b_a K_{v,a}p_a\) cannot alone pay the zero sum: a **second \(p\)-active row** is necessary. A ghost or a \(p\)-dormant copy of the clock does not pay this repeat.

If \(I_v=\{a,b\}\) in chronological order, (1) implies \(A_{ba}K_{v,a}\ne0\). Subtract the first-row gain at this same clock to obtain
\[
                 A_{ba}K_{v,a}=J h_v(v)(1-p_b/p_a).
\]
In particular \(p_b\ne p_a\). Only ten physical rows, 4 through 13, can be \(p\)-active. Spending a row for every distinct active label and an extra for each common nonzero root proves \(q+k\le10\); equality leaves no unused middle row. We do not charge the common origin: \(Jh_u(0)=0\) for every \(u\).

## 3. Exact scalar receipts and coefficient scope

Define \(j(u,v)=60\int_0^v [H(X)-H(u)]/(X-u)\,dX\), an integer polynomial. If \(H(u)=0\), it is \(60Jh_u(v)\). Exact multiplication in the 20-dimensional algebra \(\mathbb Q[u,v]/(H(u),L(v))\) gives determinant \(4159950740933951/425329947\) for \(j\). Moreover there are **integer** polynomials \(B,D,E,G\) with
\[
 B\,j-D\,H(u)-E\,L(v)=7897502=2\cdot19\cdot37\cdot41\cdot137 ,
\]
\[
 (1-v)H'(v)\big[(1-v)j(v,1)-2\big]-2=H(v)G(v).
\]
The second formula gives the displayed inverse for \(U_v\). The first proves nonvanishing on the full five-by-four root product, not just on distinct-root pairs. Its scalar conclusion that \(j\) is a unit when the displayed integer is a unit holds over **commutative rings**, without a domain hypothesis. The tableau hypotheses and stage-count application above still come from the characteristic-zero-field atlas; no positive-characteristic stage bound follows here.

The [stock Lean module](../../lean/RKCert/ReviewedNative/ERK10AdjacentInvisibleRootFibreGate.lean) kernel-checks both polynomial identities over a commutative ring and their consequences, plus the first- and second-contact scalar steps, on **4.34.1, 4.35.0, 4.36.0 and 4.37.0-rc1**. Its printed dependencies are only `propext`, `Classical.choice` and `Quot.sound`. This is not an end-to-end native theorem from the rooted tableau predicate.

The [exact replay](replay.py) reconstructs the integer cofactors from the quotient matrix and checks the mass identity. An independent direct check at the completely split prime 59 finds all 20 cleared primitive values nonzero, including the nonorigin diagonal. Run `python3 replay.py` with SymPy, or run `lean ai-generated/lean/RKCert/ReviewedNative/ERK10AdjacentInvisibleRootFibreGate.lean` from the repository root with any listed stock release.
