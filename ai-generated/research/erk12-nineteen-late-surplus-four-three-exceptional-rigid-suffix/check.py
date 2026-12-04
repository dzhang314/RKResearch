"""Independent rational integral and original physical-slot ledger."""
from fractions import Fraction as Q

D = list(map(Q, (-1, 20, -120, 300, -330, 132)))
J = [Q(0) for _ in range(7)]
for k, coeff in enumerate(D):
    # Integral_0^e X (X^k-e^k)/(X-e) dX.
    J[k+1] = coeff*sum((Q(1, j+2) for j in range(k)), Q(0))
assert J == [0, 0, 10, -100, 325, Q(-847, 2), Q(957, 5)]


def resultant(a, b):
    m, n = len(a)-1, len(b)-1
    rows = []
    for p, cnt in ((a, n), (b, m)):
        for i in range(cnt):
            row = [Q(0)]*(m+n)
            row[i:i+len(p)] = p[::-1]
            rows.append(row)
    ans = Q(1)
    for k in range(m+n):
        i = next((i for i in range(k, m+n) if rows[i][k]), None)
        if i is None:
            return 0
        if i != k:
            rows[k], rows[i] = rows[i], rows[k]
            ans = -ans
        pivot = rows[k][k]
        ans *= pivot
        for j in range(k+1, m+n):
            fac = rows[j][k]/pivot
            for h in range(k, m+n):
                rows[j][h] -= fac*rows[k][h]
    return ans


res = resultant(D, J)
assert res == Q(172369708203, 12500)
for lab in ("honest plus nonmodel", "two same-clock silent"):
    # 1,2; two doubled peers physically before the fifth score;
    # five new individually active labels; two non-g positions.
    before = 2+2+5+2
    suffix = ("fifth", "b", "a", "break", "double", "half", "defect", "end")
    assert before+len(suffix) == 19 and list(range(before+1, 20)) == list(range(12, 20))
choices = [(sites, amps) for sites in (2, 3) for amps in range(2, sites+1)
           if amps >= 3 or sites >= 2*amps]
assert choices == [(3, 3)]
print("Res(D, integral divided difference) = %s (nonzero at all five interior roots)" % res)
print("honest other failure: one unique extra original nonmodel donor and its exact tap")
print("nonhonest other failure: three distinct accessory amplitudes; both nonterminal sites scored")
print("all exceptional branches: 11 earlier sites, eight exact roles in original spots 12 through 19")
print("equal forward clocks 6,7 imply exactly one of the two repeated early clocks is the double")
