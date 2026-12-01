def mul(a,b):
    return tuple(sum(a[i]*b[j-i] for i in range(len(a)) if 0<=j-i<len(b))
                 for j in range(len(a)+len(b)-1))


def deriv(a):
    return tuple(i*a[i] for i in range(1,len(a)))


P=(3,-12,10)
Q=(135,-570,945,-708,200)
assert deriv((0,0)+Q) == tuple(30*x for x in mul((0,1),mul((-1,1),mul((-3,4),P))))
assert deriv(mul((0,0,1),mul(mul((-1,1),(-1,1)),(-3,4)))) == tuple(
    2*x for x in mul((0,1),mul((-1,1),P)))
s=mul((78,-177,100),(78,-177,100))
t=mul((-148,107),(-148,107))
assert tuple(5350*x for x in Q) == tuple(107*s[i]+3*(t[i] if i<len(t) else 0)+(5550 if not i else 0) for i in range(5))
print("EXACT: primitive coefficients and positive quartic square identity")
