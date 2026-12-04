"""Conservative parameter degrees for the two projective elimination strata."""


def budget(a_variable):
    a, b = int(a_variable), int(not a_variable)
    wp = 3*b
    # P_*(a) has degree <=3 in both placements; P_*(S)=S^3 rho(beta)
    # when a=2,b=S, while P_*(2) is constant when a=S.
    pa, pb = 3, 3*b
    d = a+pa
    ls = max(pa+2*a, wp+5*a)
    bs = max(d+wp+1, d+1+wp, ls+wp)
    U = d+5*b
    u0 = max(ls+b, d+2*b)
    u1 = max(a, b)+b
    d0 = 2+pa+U
    ga, gb = 1+6*a, 1+6*b
    c0 = max(1+2+pa+U, wp+ga+2+U, gb+u0+2+pa)
    c1 = gb+u1+2+pa
    ds = max(d0+wp+1, wp+c0, c1+bs)
    ys = max(d0+wp+wp+1, wp+c0+wp, wp+c1+bs, wp+1+ds)
    ks = ys+wp
    rs = 3*(ks+ys)
    qs = max(bs+pb, wp+bs+3*b)
    hs = ks+2*b
    regular = 20*rs
    collision = 16*qs+8*hs
    return [ls, bs, d0, c0, c1, ds, ys, ks, rs, qs, hs], regular, collision


a, a0, a1 = budget(False)
b, b0, b1 = budget(True)
assert a == [3, 7, 13, 17, 14, 21, 25, 28, 159, 13, 30]
assert b == [5, 5, 9, 13, 7, 13, 14, 14, 84, 5, 14]
assert (a0, a1, b0, b1) == (3180, 448, 1680, 192)
assert 20*(a0+a1+b0+b1) == 110000
print("doubled 6/7: regular degree", a0, "collision degree", a1, "sum", a0+a1)
print("doubled 4/5: regular degree", b0, "collision degree", b1, "sum", b0+b1)
print("20 ordered failures: at most 110000 labelled initial ratio candidates, not methods")
