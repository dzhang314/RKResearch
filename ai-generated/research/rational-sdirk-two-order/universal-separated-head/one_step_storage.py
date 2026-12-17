"""Split signed scalar test-step errors for the two shared SDIRK head grids."""
from decimal import Decimal, localcontext
from fractions import Fraction
from math import fsum
from sys import argv

from replay import Method


def round_binary(x, bits=53):
    """Nearest dyadic with the given significand bits; unbounded exponent."""
    if not x:
        return x
    a = abs(x)
    e = a.numerator.bit_length() - a.denominator.bit_length()
    if a < Fraction(2)**e:
        e -= 1
    spacing = Fraction(2)**(e-bits+1)
    q, r = divmod(a, spacing)
    mantissa = q + (2*r > spacing or (2*r == spacing and q % 2 == 1))
    return (1 if x > 0 else -1)*mantissa*spacing


def amplification(A, b, z, accumulate=sum):
    """Direct scalar Butcher solve with initial value 1 and z=h*lambda."""
    stages = []
    for row in A:
        rhs = 1 + z*accumulate(a*y for a, y in zip(row[:-1], stages))
        stages.append(rhs/(1-z*row[-1]))
    return 1 + z*accumulate(x*y for x, y in zip(b, stages))


def rational_response_coefficients(A, b):
    """Coefficients of R in w=z/(1-z) for a diagonal-one tableau."""
    assert all(row[-1] == 1 for row in A)
    rows = [[(j,a) for j,a in enumerate(row[:-1]) if a] for row in A]
    v = [1]*len(A)
    coefficients = [Fraction(1)]
    # On the scalar test equation Y=(1+w)1+w(A-I)Y, hence
    # R=1+w*b^T sum_{k>=0} w^k (A-I)^k 1; strictness terminates it.
    for _ in A:
        coefficients.append(sum(x*y for x,y in zip(b,v)))
        v = [sum(a*v[j] for j,a in row) for row in rows]
        if not any(v):
            break
    assert not any(v)
    while not coefficients[-1]:
        coefficients.pop()
    return coefficients


def decimal(x):
    return Decimal(x.numerator)/Decimal(x.denominator)


def comparison(p, centered, zs):
    method = Method(p).build_block_reuse(centered=centered)
    A, b = method.A, method.b
    A_store = [list(map(round_binary, row)) for row in A]
    b_store = list(map(round_binary, b))
    A_float = [list(map(float, row)) for row in A_store]
    b_float = list(map(float, b_store))
    print("grid", "centered" if centered else "original", "p", p,
          "stages", len(A), "A_inf", f"{float(max(sum(map(abs,row)) for row in A)):.8e}",
          "b_l1", f"{float(sum(map(abs,b))):.8e}", flush=True)
    ideal = []
    for z in zs:
        exact = amplification(A, b, z)
        b_only = amplification(A, b_store, z)
        stored = amplification(A_store, b_store, z)
        executed = Fraction(amplification(A_float, b_float, float(z), fsum))
        with localcontext() as ctx:
            ctx.prec = 90
            errors = (decimal(exact)-decimal(z).exp(), decimal(b_only-exact),
                      decimal(stored-b_only), decimal(executed-stored))
            print(str(z), *(f"{x:.8e}" for x in errors), flush=True)
        ideal.append(exact)
    return ideal,rational_response_coefficients(A,b)


if __name__ == "__main__":
    orders = list(map(int, argv[1:])) or [10, 12, 15]
    zs = [Fraction(-1,d) for d in (128, 8, 2, 1)]
    print("z, exact-method error, b-storage increment, A-storage increment, binary64 arithmetic increment", flush=True)
    for p in orders:
        original,original_response = comparison(p, False, zs)
        centered,centered_response = comparison(p, True, zs)
        print("exact amplification agreements at these test points:",
              [x == y for x,y in zip(original,centered)], flush=True)
        print("polynomial degrees in z/(1-z):",len(original_response)-1,len(centered_response)-1,
              "identical rational stability function:",original_response == centered_response,flush=True)
