"""Rebuild local transposed matrices from independent weighted taps. No child-weight inverse."""
import sympy as S


def run():
    g, t, x, y, m, n, U, V, B, C = S.symbols("g t x y m n U V B C")
    b = S.Matrix([B, C, m, n])
    M = S.Matrix([[0, 0, 0, 0], [t*C/B, 0, 0, 0],
                  [(x*m-U)/B, U/C, 0, 0], [(y*n-V)/B, V/C, 0, 0]])
    H = S.diag(0, t, x, y)
    D = M + g*S.eye(4)
    Y = H + g*S.eye(4)
    assert all(S.cancel(z) == 0 for z in M*b-H*b)
    third = 2*M*H**2*b-M**2*H*b-H*M*H*b
    assert all(S.cancel(z-w) == 0 for z, w in zip(third, (0, 0, U*t*(2*t-x), V*t*(2*t-y))))
    d = 2*D*Y*b - Y**2*b
    beta = g*g + 2*g*t - t*t
    E, R = 4*t*g*g-beta*(2*g-t), 2*g*g*t*(3*t-2*g)
    read = (g*g*H*d - beta*M*d).subs({x: 2*t, y: 2*t})
    assert all(S.cancel(z-w) == 0 for z, w in zip(read, (0, 0, t*(U*E-R*m), t*(V*E-R*n))))
    # A common projective signed column, not equality of original b values.
    wedge = V*m-U*n
    assert S.expand(U*(V*E-R*n)-V*(U*E-R*m) - R*wedge) == 0
    Q = M.subs({x: 2*t, y: 2*t})
    assert S.cancel(B*(V*Q[2, 0]-U*Q[3, 0])-2*t*wedge) == 0
    assert S.cancel(V*Q[2, 1]-U*Q[3, 1]) == 0
    print("literal signed four-row matrix: D1, both true clocks, both residuals, weight and two tap minors verified")
    # The explicit E=0 residue keeps the two child weights zero and both
    # feeding taps nonzero. Represents a local read only, not a full tableau.
    a = S.symbols("a")
    ideal = a**3-4*a*a-a+2
    assert S.Poly(ideal, a).is_irreducible
    sub = {g:1, t:a, x:2*a, y:2*a, B:1, C:1, m:0, n:0, U:1, V:2}
    assert S.rem(E.subs(sub), ideal, a) == 0
    assert S.gcd(R.subs(sub), ideal) == 1
    assert all(S.rem(S.cancel(i.subs(sub)), ideal, a) == 0 for i in [*third, *read])
    print("original irreducible cubic E=0: both receiving-coordinate weights zero, both feeds nonzero; R is a unit")
    pairs = [(a,r) for a in range(1,8) for r in range(1,8) if a+r<=8 and a!=2 and r!=2]
    strict = [(a,r) for a,r in pairs if min(a,r)>1]
    central = [q for q in strict if q[0]<=4<=8-q[1]]
    rigid = [q for q in strict if q not in central]
    assert all(r==1 for a,r in pairs if a>=6) and all(a==1 for a,r in pairs if r>=6)
    assert rigid == [(3,5),(5,3)] and all(sum(q)==8 for q in rigid)
    print("neither end doubled first: attainable central cover", central, "; remaining tight pairs", rigid)


if __name__ == "__main__":
    run()
