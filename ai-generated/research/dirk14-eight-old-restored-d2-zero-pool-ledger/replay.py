"""Check the algebra and finite implications of the zero-pooled ledger."""
from sympy import symbols, expand

w, x, a = symbols("w x a")
d1 = w*(a*x-x*x/2)
d2 = w*(a*x*x-x**3/3)
assert expand(x*d1-d2) == -w*x**3/6
for ell in range(11):
    for eta in [0, 1]:
        if eta and not ell:
            continue
        for groups in range(ell+1-eta, 11):
            if groups+ell+eta <= 10:
                assert 2*ell+1 <= 10 and ell <= 4
for m in range(8, 12):
    for supp in range(1, 7):
        assert (min(supp, 4)+m-7 > 4) == (supp >= 12-m)
print("True D1/D2 self conflict; at most four vertical off groups; four grade-pooling thresholds.")
