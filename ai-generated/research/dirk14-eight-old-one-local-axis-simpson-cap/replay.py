"""Verify the actual third-degree Simpson inlet and fourth-degree next hull."""
from sympy import Rational as Q, expand, integrate, symbols

t, b, v, x = symbols("t b v x")


def check(a, b):
    assert expand(a-b) == 0


check(integrate(t*(t-b)*(t-v), (t, 0, v)), v**3*(2*b-v)/12)
nodes, taps = [0, b, 2*b], [b/3, 4*b/3, b/3]
for j in range(4):
    check(sum(w*u**j for w, u in zip(taps, nodes)), (2*b)**(j+1)/(j+1))
d4 = sum(w*u**4 for w, u in zip(taps, nodes))-(2*b)**5/5
check(d4, 4*b**5/15)
check(d4-b**4*taps[1]/5, 0)
cardinal_num = t*(t-2)*(t-x)
cardinal_num_at_b = x-1
jcard = integrate(cardinal_num, (t, 0, x))
check(jcard, -x**3*(x-4)/12)
J = integrate(t*(t-1)*(t-2)*(t-x), (t, 0, x))
check((x-1)*J+jcard/5, -x**3*(x-2)**3/20)
assert cardinal_num.subs(t, 1).expand() == cardinal_num_at_b
print("Exact true D3 Simpson rule, D4 normalization, and separated next D4 hull obstruction.")
