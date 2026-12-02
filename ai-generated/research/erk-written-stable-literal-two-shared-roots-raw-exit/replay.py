"""Fixed omitted-factor primitive certificate, with no external requirements."""
prime = 181
P = (0, -1, 20, -120, 300, -330, 132)  # ascending degrees
D = P[1:]


def evaluate(coefficients, x):
    value = 0
    for coefficient in reversed(coefficients):
        value = (x * value + coefficient) % prime
    return value


def omit_factor(a):
    quotient = [0] * 6
    quotient[5] = P[6] % prime
    for n in range(4, -1, -1):
        quotient[n] = (P[n + 1] + a * quotient[n + 1]) % prime
    assert (P[0] + a * quotient[0]) % prime == 0
    return quotient


roots = [a for a in range(prime) if evaluate(D, a) == 0]
assert roots == [52, 81, 91, 101, 130]
assert D[-1] % prime != 0
print("prime a J(P/(X-a))(a) J(P/(X-a))(1)")
for a in roots:
    J = [0] + [q * pow(i + 1, -1, prime) % prime
               for i, q in enumerate(omit_factor(a))]
    ja, j1 = evaluate(J, a), evaluate(J, 1)
    assert ja != 0 and j1 != 0
    print(prime, a, ja, j1)
