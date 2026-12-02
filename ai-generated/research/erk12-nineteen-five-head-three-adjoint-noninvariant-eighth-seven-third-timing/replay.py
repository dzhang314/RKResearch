"""The exact scalar difference in the original third-at-13 proof."""

import sympy as sy

a, w = sy.symbols("a w")
one = sy.Integer(1)


def JQ(x):
    return x**3/3-x**2/2


def JP(x):
    return x**4/4-(a+1)*x**3/3+a*x**2/2


def JXP(x):
    return x**5/5-(a+1)*x**4/4+a*x**3/3


theta = JXP(one)/JP(one)
B = JQ(one)/JP(one)
L = (JQ(w)*JP(one)-JQ(one)*JP(w))/((w-1)*JP(one)*JP(w))
k = (JXP(w)-theta*JP(w))/((w-1)*JP(w))
gate = sy.factor(k*(1/(w-a)-B)/L-(w-theta))
assert sy.cancel(gate+w*(w-1)/(5*(w-a))) == 0
print("EXACT: third-at-13 scalar obstruction")
