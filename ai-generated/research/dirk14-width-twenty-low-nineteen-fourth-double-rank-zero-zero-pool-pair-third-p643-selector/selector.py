#!/usr/bin/env python3
"""Single fixed split-prime selector. Read scope and transfer in README.md."""
import hashlib
import json
from itertools import combinations
from math import comb, isqrt

P = 643


def trim(coefficients):
    data = [a % P for a in coefficients]
    while len(data) > 1 and data[-1] == 0:
        data.pop()
    return tuple(data)


def evaluate(poly, x):
    result = 0
    for coefficient in reversed(poly):
        result = (result * x + coefficient) % P
    return result


def multiply(a, b):
    result = [0] * (len(a) + len(b) - 1)
    for i, f in enumerate(a):
        for j, g in enumerate(b):
            result[i + j] = (result[i + j] + f * g) % P
    return trim(result)


def factor_product(roots):
    result = (1,)
    for z in roots:
        result = multiply(result, (-z, 1))
    return result


def monic_divmod(numerator, divisor):
    if len(divisor) < 2 or divisor[-1] != 1 or len(numerator) < len(divisor):
        raise ArithmeticError("malformed monic division")
    dividend = list(numerator)
    d = len(divisor) - 1
    quotient = [0] * (len(numerator) - d)
    for k in reversed(range(len(quotient))):
        lead = dividend[k + d] % P
        quotient[k] = lead
        for j, dj in enumerate(divisor):
            dividend[k + j] = (dividend[k + j] - lead * dj) % P
    if any(dividend[d:]):
        raise ArithmeticError("long division did not clear top coefficients")
    return trim(quotient), trim(dividend[:d])


def main():
    if any(P % d == 0 for d in range(2, isqrt(P) + 1)):
        raise ArithmeticError("prime ingress")
    integer_l7 = [(-1) ** (7 - k) * comb(7, k) * comb(7 + k, k)
                  for k in range(8)]
    if integer_l7[-1] != 3432 or 3432 % P == 0 or 10 % P == 0:
        raise ArithmeticError("unit ingress")
    monic = trim(a * pow(3432, -1, P) for a in integer_l7)
    split_roots = tuple(x for x in range(P) if evaluate(monic, x) == 0)
    if len(split_roots) != 7 or 0 in split_roots or factor_product(split_roots) != monic:
        raise ArithmeticError("split root ingress")
    digest = hashlib.sha256()
    product = 1
    zeros = []
    seen = set()
    inv5, inv10 = pow(5, -1, P), pow(10, -1, P)
    for rho in split_roots:
        alpha, beta = 6 * rho * inv5 % P, 3 * rho ** 2 * inv10 % P
        for a, t in combinations((z for z in split_roots if z != rho), 2):
            role = (rho, a, t)
            if role in seen:
                raise ArithmeticError("duplicate role")
            seen.add(role)
            quotient, rem = monic_divmod(monic, factor_product(role))
            if rem != (0,) or len(quotient) != 5 or quotient[-1] != 1:
                raise ArithmeticError("role quotient ingress")
            _, reduced = monic_divmod(quotient, (beta, -alpha % P, 1))
            v_direct, u_direct = 1, 0
            complement = [z for z in split_roots if z not in role]
            if len(complement) != 4:
                raise ArithmeticError("role complement ingress")
            for z in complement:
                v_direct, u_direct = ((-z * v_direct - beta * u_direct) % P,
                                      (v_direct + (alpha - z) * u_direct) % P)
            if reduced != trim((v_direct, u_direct)):
                raise ArithmeticError("independent quadratic remainder disagreement")
            value = (9 * rho * u_direct + 16 * v_direct) % P
            digest.update(f"{rho},{a},{t},{u_direct},{v_direct},{value}\n".encode("ascii"))
            product = product * value % P
            if value == 0:
                zeros.append(role)
    if len(seen) != 105:
        raise ArithmeticError("incomplete role census")
    print(json.dumps({"prime": P, "roots": split_roots, "roles": len(seen),
                      "dual_agreements": len(seen), "ledger_sha256": digest.hexdigest(),
                      "product": product, "zero_roles": zeros},
                     sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
