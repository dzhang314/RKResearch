"""Reconstruct the order 13 to 20 literals from the smaller reverse charts.

This script explains the search witnesses. Independent verification is by
verify.py --literal, which does not import this code or either constructor.
"""
import argparse
import json
import sys
from fractions import Fraction as F
from math import comb, factorial, lcm, prod
from pathlib import Path

BASE = Path(__file__).resolve().parent
sys.path[:0] = [str(BASE / "order-15-factorial-39"), str(BASE / "order-17-factorial-51"), str(BASE)]
import construct as rk
import design17 as ds
from build import (Z, O, H, BOUND, cardinal, dot, eval_chart, hull, mean, mul,
                   pad, peval, prim, row_for_x, sc, vadd)


def decoder(ops, rows, width):
    return [pad(rk.read(ops, rows, lambda j: F(j == i))[0], width)
            for i in range(len(ops))]


def grade_six(b):
    centers = (Z, F(1,3), b)
    a, ops, rows = rk.short(5)
    points, values = rk.prepend((ops, rows), [(1+u)/2 for u in centers[1:]], a)
    weights = [1 / ((1-u*u)**2 * prod(u*u-v*v for v in centers if u != v))
               for u in centers]
    return a, ops[:3]+ops[4:]+points, rows[:3]+rows[4:]+values, centers, weights


def forward(p):
    if p >= 15:
        from weighted_middle import prepare
        a, ops, rows, _, pin = prepare(rk, 15, peval, mul, vadd, sc, cardinal)[:5]
        return a, decoder(ops, rows, len(a)), lambda f: pin([(-1)**i*y for i,y in enumerate(f)])
    a, ops, rows, centers, weights = grade_six(F(2,3) if p == 13 else F(1,2))
    return a, decoder(ops, rows, len(a)), lambda f: dot(weights, [peval(f, -u) for u in centers])


def reverse_sixteen(grid_id):
    a, ops, rows, centers, weights = grade_six(F(1,4))
    sites = [F(-1,2), F(-1,3), F(1,3)]
    points, values = rk.prepend((ops, rows), [(1+u)/2 for u in sites], a)
    contrast = lambda j: dot(weights, [((1+u)/2)**j for u in centers])
    data = decoder(ops[:2]+points+[contrast], rows[:2]+values+[[Z]*8+weights], len(a))
    q = hull([-O, O, *sites, F(2,3)])
    assert dot(weights, [peval(q, u) for u in centers]) == 0
    if grid_id:
        radii = (1,2,3,4,6,8,12) if grid_id == 1 else (3,4,6,9,10,12,16)
        grid = sorted([Z]+[F(s*i,12) for i in radii for s in (-1,1)])
    else:
        grid = [F(i,12) for i in (-36,-24,-18,-12,-10,-9,-8,-6,-4,-3,0,3,4,6,12,18)]
    late = [-O, sites[0], sites[1], Z, sites[2], F(1,4)]
    return a, data, [q], [[Z]*j+[O,O] for j in range(7)], grid, late


def design(p, grid_id):
    if p == 16:
        return reverse_sixteen(grid_id)
    if p == 13 and grid_id:
        a = rk.eight_row_grade_five()[0][:6]
        ops = [rk.eval_at(Z), rk.eval_at(O), rk.moment(0),
               lambda j: F(1,3)**j - F(64,81)*F(1,2)**j - F(4,81)]
        rows = [rk.basis(0,6), rk.basis(4,6), [F(1,6), Z, F(2,3), F(1,6), Z, Z],
                [Z, Z, F(-64,81), F(-4,81), Z, O]]
        missing = [mul(H,[O,F(1,3)]), mul(H,[Z,F(1,3),O])]
        high = [[Z]*j + [O,O] for j in range(5)]
        late = [-6, -3, -2, 0, -5 if grid_id == 1 else -8]
    elif p == 13:
        a, ops, rows = rk.eight_row_grade_five()
        a, ops, rows = a[:-1], ops[:1]+ops[2:], [r[:7] for r in rows[:1]+rows[2:]]
        missing = [hull([-O, -F(1, 3), Z, O])]
        pin = lambda f: peval(f, -F(1, 3)) - F(17, 81)*peval(f, O)
        x = [[Z]*j + [O, O] for j in range(5)]
        high = [vadd(v, sc(x[0], -pin(v)/pin(x[0]))) for v in x[1:]]
        grid, late = range(-6, 7), [-6, -3, -2, 0, -5]
    else:
        assert p in (14,15)
        a, ops, rows = rk.short(5)
        missing = [[Z]*j + H for j in (1, 3)]
        high = [[Z]*j + H for j in range(5)]
        grid, late = [*range(-6, 4), 6, 7, 8, 9], [-6, -2, 0, 2, -1]
    if p == 15:
        grid, late = range(-6, 9), [-6, -2, 0, 2, -4, 8]
        if grid_id:
            omitted = (3,4) if grid_id == 1 else (1,5)
            nodes = [F(i,6) for i in grid if i not in omitted]
            q = hull(nodes)
            # The final node makes the degree-14 nodal polynomial have zero mean.
            nodes.append(mean([Z]+q)/mean(q))
            assert len(set(nodes)) == 14 and not mean(hull(nodes))
            return (a, decoder(ops, rows, len(a)), missing, high,
                    sorted(nodes), [F(i,6) for i in late])
    elif grid_id:
        grid = range(-6,7) if grid_id == 1 else [-8,-7,-6,-3,-2,-1,0,1,2,3,6,7,8]
    return (a, decoder(ops, rows, len(a)), missing, high,
            [F(i, 6) for i in grid], [F(i, 6) for i in late])


def rational_inverse(rows):
    """Invert the leading square submatrix over Q; unused rows have zero weight."""
    n = len(rows[0])
    a = [row+rk.basis(i,len(rows)) for i,row in enumerate(rows[:n])]
    for j in range(n):
        pivot = next(k for k in range(j,n) if a[k][j])
        a[j],a[pivot] = a[pivot],a[j]
        a[j] = sc(a[j], O/a[j][j])
        for i in range(n):
            if i != j:
                a[i] = vadd(a[i], sc(a[j], -a[i][j]))
    return [r[n:] for r in a], None


def end_reverse(p, seed, grid_id):
    """Retain the lower decoder and omit two coordinates at the next degree."""
    if p == 19:
        from weighted_middle import prepare
        b, ops, rows, _, h, hr, *_ = prepare(rk,15,peval,mul,vadd,sc,cardinal)
        sites = [F(-2), F(-1,2), F(1,3), F(1,2)]
        points, values = rk.prepend((ops, rows), [(1+v)/2 for v in sites], b)
        h_op = lambda j: h([F(comb(j,k),2**j) for k in range(j+1)])
        ro, rr = ops[:1]+points+[h_op], rows[:1]+values+[hr]
        extra, row = ops[1], rows[1]
        factor = [O,O]
        labels = ([-12,-10,-8,*range(-6,8),9,12] if grid_id == 1 else
                  [-13,-12,*range(-7,9),12])
    else:
        b, ro, rr = rk.long(9, True, seed, symmetric_last=True)
        b, ro, rr = b[:25], ro[:7], [r[:25] for r in rr[:7]]
        _, ops, rows = rk.long(8, True, seed, regular_grade8=True)
        extra, row = ops[3], rows[3]
        factor = H
        radii = (1,2,3,4,5,6,7,8,12) if grid_id == 1 else (1,2,3,4,5,6,9,10,12)
        labels = sorted([0]+[s*i for s in (-1,1) for i in radii])
    d0 = decoder(ro+[extra], rr+[row], len(b))
    # The two omitted coordinates use monic null polynomials in v=2y-1.
    def centered(op,j):
        return sum(comb(j,k)*(-1)**(j-k)*2**k*op(k) for k in range(j+1))
    n = len(ro)
    m = [[centered(f,j) for j in range(n)] for f in ro]
    missing = []
    for i in range(n,n+2):
        coeff, _ = rk.solve(m, [-centered(f,i) for f in ro])
        missing.append(pad(coeff,i)+[O])
    high = [[Z]*j+factor for j in range(8)]
    return b, d0, missing, high, [F(i,6) for i in labels], [-F(2), *ds.S, F(2)]


def higher_charts(p, grid_id):
    """Use the original forward matrices and vary only the reverse interpolation."""
    seed = json.loads((BASE.parent / "erk-eleven-twelve-moment-splice/paid9-seed.json").read_text())
    a, ops, rows = rk.long(8 if p == 17 else 9, False, seed, regular_grade8=(p == 17))
    fd = decoder(ops, rows, len(a))
    pins = [(-2487,-6632,1473,3928,5433,14488,9393,25048)]
    if p >= 19:
        return a, fd, *end_reverse(p, seed, grid_id), pins
    reverse, ops, rows, centers, weights = grade_six(F(1,2))
    sites = [F(-1,2), F(-1,3), F(1,3)]
    if p == 17:
        sites = sites[:1 if grid_id else 2]
        grid = [F(i,6) for i in range(-10,8) if i != (7,-10,-1)[grid_id]]
        late, pins = ds.S, ds.PINS
    else:
        grid = ds.GRID if grid_id == 1 else [F(i,6) for i in range(-9,10) if abs(i) != 8]
        late = (*ds.S, -F(3,2), F(3,2))
    points, values = rk.prepend((ops, rows), [(1+v)/2 for v in sites], reverse)
    contrast = lambda j: dot(weights, [((1+u)/2)**j for u in centers])
    keep = 5-len(sites)
    d0 = decoder(ops[:keep]+points+[contrast], rows[:keep]+values+[[Z]*8+weights],
                 len(reverse))
    h = lambda f: dot(weights, [peval(f,u) for u in centers])
    q = mul(H, hull(sites))
    missing = [vadd([Z]*j+q, sc(q, -h([Z]*j+q)/h(q))) for j in range(1, 5-len(sites))]
    high = [[Z]*j+[O,O] for j in range(7)]
    return a, fd, reverse, d0, missing, high, grid, late, pins


def pin_quotient(pins, late, base):
    """Impose the forward constraints without changing the values at the late sites."""
    n = len(pins[0])
    directions = [pad([Z]*j+hull(late), n) for j in range(len(pins))]
    matrix = [[dot(v,w) for w in directions] for v in pins]
    coeffs, _ = rk.solve(matrix, [-dot(v,pad(base,n)) for v in pins])
    for w, c in zip(directions, coeffs, strict=True):
        base = vadd(base, sc(w,c))
    return mul(H,base)


def literal(p, grid_id):
    # Use the same fraction-free minor algorithm at every order.
    rk.PAID = ds.PAY = factorial(p)
    if p >= 17:
        a, fd, reverse, d0, missing, high, grid, late, pins = higher_charts(p, grid_id)
        bound, moments = H, 3 if p == 17 else 2
    else:
        a, fd, pin = forward(p)
        reverse, d0, missing, high, grid, late = design(p, grid_id)
        bound, moments = BOUND, 2
    left_inverse = rational_inverse if grid_id else ds.paid_inv
    k, nf = len(reverse), len(a)
    live = sorted(set(grid) - set(late) - {O,-O})
    early, later = live[:len(missing)+1], live[len(missing)+1:]
    def quadrature_weight(x):
        poly = hull(u for u in grid if u != x)
        return mean(poly)/peval(poly, x)

    w = {x: quadrature_weight(x) for x in grid}
    point = lambda v: eval_chart(d0, (O+v)/2)
    integral = lambda v: row_for_x(d0, (O+v)/2)
    kernels = [prim(q) for q in missing]
    top = mul(bound, hull(late))
    if p < 17:
        assert rk.unit(pin(top))
    # Promote the missing coordinates on early samples. Keep a second copy
    # of each row with the live sample weights factored out, for transposition.
    low, _ = left_inverse([[w[x]*peval(q, x) for q in missing] for x in early])
    eta = []
    for row in low:
        scaled = [w[x]*u for x, u in zip(early, row, strict=True)]
        old = [-dot(scaled, v) for v in zip(*(point(x) for x in early), strict=True)]
        eta.append((old+scaled, old+row))

    def lift(x, mode, offset=None):
        v = integral(x) if offset is not None else point(x)
        v = pad(v, k+len(early))
        for i, pair in enumerate(eta):
            c = peval(missing[i], x) if offset is None else peval(kernels[i], x)+offset[i]
            v = vadd(v, sc(pair[mode], c))
        return v

    # Solve the scalar moment equations for each missing coordinate, followed
    # by one augmented interpolation that separates the high polynomial.
    inverse, _ = left_inverse([[w[x]*peval(top,x)*x**j for j in range(moments)] for x in later])
    mask = {x: [-peval(q, x) for q in kernels] for x in early}
    for x in later:
        mask[x] = []
    for i in range(len(missing)):
        rhs = [-sum(w[x]*peval(top,x)*x**j*mask[x][i] for x in early) for j in range(moments)]
        for x, u in zip(later, zip(*inverse, strict=True), strict=True):
            mask[x].append(dot(rhs, u))
    recovery, _ = left_inverse([[w[x]*peval(q, x) for q in high] +
                            sc(mask[x], w[x]) for x in live])
    r = [list(row) for row in reverse] + [integral(x) for x in early]
    normalized = r.copy()
    beta = [O]*k + [w[x] for x in early]
    clocks = [2*sum(row, Z)-O for row in reverse] + early
    zeros = [Z]*len(missing)

    def append(x, weight, shift, taps=None):
        for mode, bank in enumerate((r, normalized)):
            row = lift(x, mode, shift)
            if taps is not None:
                row = pad(row, k+len(live))
                for j, (u, tap) in enumerate(zip(live, taps, strict=True)):
                    row[k+j] += tap if mode else w[u]*tap
                    row = vadd(row, sc(lift(u, mode), -w[u]*tap))
            bank.append(row)
        beta.append(weight)
        clocks.append(x)

    for x in later:
        append(x, w[x], mask[x])
    for row in reverse:
        r.append(row)
        normalized.append(row)
        beta.append(-O)
        clocks.append(2*sum(row, Z)-O)
    for x in grid:
        if x not in live:
            append(x, w[x], zeros)
    # At orders 19 and 20 only the lower source interpolation also needs -1.
    lower = [-O]+list(late) if p >= 19 else late
    boundary = BOUND if p >= 19 else bound
    for x in lower:
        base = sc(cardinal(lower,x), O/peval(boundary,x))
        e = mul(boundary, base)
        offset = [-sum(w[u]*peval(e, u)*mask[u][i] for u in live)
                  for i in range(len(missing))]
        if p < 17:
            e = vadd(e, sc(top, -pin(e)/pin(top)))
        elif x not in late:
            e = [Z]
        else:
            base = sc(cardinal(late,x), O/peval(H,x)) if p >= 19 else base
            e = pin_quotient(pins, late, base)
        values = [mean(mul(e, prim(q))) for q in high]+zeros
        taps = [dot(values, column) for column in zip(*recovery, strict=True)]
        append(x, O, offset, taps)
        append(x, -O, zeros)

    n = len(beta)
    assert all(sum(row, Z) == (O+x)/2 for row, x in zip(r, clocks, strict=True))
    assert all(row[j] == beta[j]*normalized[i][j] for i, row in enumerate(r)
               for j in range(len(row)))
    beta = beta[::-1]
    x = [(O-u)/2 for u in reversed(clocks)]
    nt = [pad(row,n)[::-1] for row in reversed(normalized)]
    points = [eval_chart(fd,u) for u in x]
    for i, u in enumerate(x):
        t = [beta[j]*nt[j][i] for j in range(n)]
        assert not any(t[i:])
        old = [c-dot(t,col) for c,col in zip(row_for_x(fd,u), zip(*points), strict=True)]
        a.append(old+t[:i])
    out, b, _ = rk.merge(a, [Z]*nf+beta)
    assert len(out) == {13:29, 14:32, 15:38, 16:44, 17:50, 18:57, 19:64, 20:70}[p] - bool(grid_id)
    d = lcm(*(v.denominator for row in out for _,v in row), *(v.denominator for v in b))
    assert grid_id or rk.paid_integer(d)
    return dict(A=[[str(dict(row).get(j,Z)) for j in range(i)] for i,row in enumerate(out)],
                b=list(map(str,b)), coefficient_common_denominator=str(d))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("p", type=int, choices=range(13,21))
    parser.add_argument("--grid", type=int, choices=(1,2), default=0,
                        help="one of the two shorter rational constructions")
    args = parser.parse_args()
    if args.p >= 18 and not args.grid:
        parser.error("orders 18–20 require --grid 1 or --grid 2")
    print(json.dumps(literal(args.p, args.grid), indent=2))
