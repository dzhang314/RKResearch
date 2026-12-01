#!/usr/bin/env python3
"""Exact new sigma-clock gate, then replay prior scalar leaves."""
from pathlib import Path
import runpy
import sympy as s

Y, t, u, x, a, b = s.symbols("Y t u x a b")


def J(f):
    v = s.integrate(s.expand(f), Y)
    return s.expand(v-v.subs(Y, 0))


Q = (Y-t)*(Y-u)
T = (Y-t)**2
H = J(Q)
Jt = J(T)
res = s.factor(Jt.subs(Y,t)*H.subs(Y,u)-Jt.subs(Y,u)*H.subs(Y,t))
assert s.expand(res-t**2*u*(t-u)**3/6) == 0
j2 = s.cancel(12*J(H)/Y**2)
j3 = s.cancel(120*J(J(H))/Y**3)
assert s.expand((j3-2*j2)-(-(t+u)*Y+8*t*u)) == 0
assert s.expand(j2.subs({t+u:a,t*u:b}, simultaneous=True)
                - (Y**2-2*(t+u)*Y+6*t*u).subs({t+u:a,t*u:b},
                                                simultaneous=True)) == 0
assert s.solve([x**2-2*a*x+6*b, 2*x**2-5*a*x+20*b], [a,b]) == {
    a:4*x/5, b:x**2/10
}

base = Path(__file__).resolve().parent.parent
for directory, file in (
    ("erk12-nineteen-minimal-sixth-three-label-mixed",
     "check_three_label_mixed.py"),
    ("erk12-nineteen-minimal-sixth-three-label-signed-row-r3",
     "check_signed_row_r3.py"),
    ("erk12-nineteen-minimal-sixth-three-label-literal-radau",
     "check_literal_radau_kernel.py"),
):
    source = base/directory/file
    assert source.is_file(), f"requires declared earlier scalar replay: {source}"
    runpy.run_path(str(source), run_name="__main__")
print("localized sigma timing, genuine dual-zero and protected Radau scalars PASS")
