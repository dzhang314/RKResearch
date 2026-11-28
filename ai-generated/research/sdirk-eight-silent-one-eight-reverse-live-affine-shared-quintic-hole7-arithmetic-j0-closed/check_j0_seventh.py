"""Exact arithmetic-front literal seventh-hole J=0 proof; all physical silences."""
from early_loss_model import branch, g, zero, lift, exact, inverse, univ, coeffs
from flint import fmpq, nmod_poly, fq_default_ctx, fq_default_poly_ctx, fmpz_mod_poly_ctx
from collections import Counter
from functools import reduce
from time import monotonic

PRIME = 1129


def over_field_div(P, Q, M, red):
    """Exact gamma division in the specific field Q[s]/M."""
    n = Q.degrees()[2]
    ui = inverse(coeffs(Q, 2)[n], M)
    T, V = P, zero
    while T and T.degrees()[2] >= n:
        m = T.degrees()[2]
        a = red(coeffs(T, 2)[m] * ui) * g**(m-n)
        V += a
        T = red(T-a*Q)
        assert not T or T.degrees()[2] < m
    assert not T and red(V*Q) == P
    return V


def norm(A, M):
    assert A.degrees()[1] == 0
    q = univ(lift(M).resultant(A, 0), 2)
    assert q
    return q/q.leading_coefficient()


def project(which):
    M, red, pegs, graph, reg, loss = branch(which)
    delta, na, nb, F4, F5, hc = reg
    assert [v.degrees()[1:] for v in (delta, na, nb, F4, F5)] == [
        (3, 7), (3, 3), (0, 4), (3, 7), (3, 11)]
    raw = red(F4.resultant(F5, 1))
    assert raw.degrees()[1:] == (0, 51)
    assert min(k for _, _, k in raw.to_dict()) == 9
    G = over_field_div(exact(raw, g**9), red(nb**3), M, red)
    assert G.degrees()[1:] == (0, 30)
    d = M.degree()
    absolute = norm(G, M)
    assert absolute.degree() == 30*d

    # Rank loss: n_alpha = n_beta = 0 at the original ab anchor, but
    # actual Ds != 0 gives the nonzero alternate as anchor. Only rows 2–5.
    F5as = loss[4]
    loc = red(na.resultant(F5as, 1))
    assert loc.degrees()[1:] == (0, 39)
    v, w = norm(nb, M), norm(loc, M)
    assert (v.degree(), w.degree()) == (4*d, 39*d) and v.gcd(w) == 1
    print(f's degree {d}: early ab rank loss absolute norms {4*d}/{39*d} gcd 1; '
          f'regular relative gamma degree 30, absolute degree {30*d}', flush=True)
    return M, G, absolute, pegs, graph, reg


def mod(q):
    q = fmpq(q)
    return int(q.numerator)*pow(int(q.denominator), -1, PRIME)%PRIME


def nmod(U):
    return nmod_poly([mod(c) for c in U.coeffs()], PRIME)


def factors(P):
    l, ff = P.factor()
    C = nmod_poly([int(l)], PRIME)
    for f, e in ff:
        C *= f**e
    assert C == P
    return ff


def complete_local(which):
    M, G, absG, pegs, graph, reg = project(which)
    factors_s = factors(nmod(M))
    assert [(f.degree(), e) for f, e in factors_s] == [(1, 1)]*M.degree()
    data = G.to_dict()
    full = nmod_poly([1], PRIME)
    tally = Counter()
    for hf, _ in factors_s:
        S = -int(hf[0])*pow(int(hf[1]), -1, PRIME)%PRIME
        v = [0]*31
        for (i, j, k), q in data.items():
            assert j == 0
            v[k] = (v[k]+mod(q)*pow(S, i, PRIME))%PRIME
        Gs = nmod_poly(v, PRIME)
        assert Gs.degree() == G.degrees()[2] == 30
        full *= Gs*pow(int(Gs.leading_coefficient()), -1, PRIME)
        for f, e in factors(Gs):
            assert e == 1
            K = fq_default_ctx(modulus=fmpz_mod_poly_ctx(PRIME)([int(x) for x in f.coeffs()]), var='g')
            W = fq_default_poly_ctx(K)
            gg, ss = K.gen(), K(S)
            sp = [ss**j for j in range(4)]
            gp = [gg**j for j in range(12)]

            def read_r(A):
                cc = [K(0)]*(A.degrees()[1]+1)
                for (i, j, k), q in A.to_dict().items():
                    cc[j] += mod(q)*sp[i]*gp[k]
                return W(cc)

            F4, F5 = map(read_r, reg[3:5])
            assert [p.degree() for p in (F4,F5)] == [3, 3]
            rpoly = F4.gcd(F5)
            assert rpoly.degree() == 1
            rr = -rpoly[0]/rpoly[1]
            def value(A):
                return read_r(A)(rr)
            a,b,s,y,t = map(value,pegs)
            assert s == ss and y == 6+4*t-s and 2*t*t == 1
            D,RA,RT,FC,FO = map(value,graph)
            DL,nA,nB = map(value,reg[:3])
            hh = list(map(value,reg[5]))
            assert all(u != 0 for u in (D,DL,nA,nB,gg,hh[4]))
            assert hh[4] == 70*gg**4*nA
            fiber(K,W,gg,rr,a,b,s,y,t,D,RA,RT,DL,nB,hh)
            tally[f.degree()] += 1
    assert nmod(absG) == full
    print(f'p={PRIME}: all relative gamma degrees 30; full absolute degree {full.degree()}; '
          f'complete fiber degrees {dict(sorted(tally.items()))}',flush=True)
    return tally


def fiber(K,W,g,r,a,b,s,y,t,D,RA,RT,DL,nB,hh):
    z = K(0)
    Y = W.gen()
    h = W(hh)                                    # DL*H(g*Y), including literal row six
    L4 = lambda V: 70*V**4-140*V**3+90*V**2-20*V+1
    m = (1+6*t)/2
    ha,hb = (a-1)/2,(b-1-m)/2
    assert all(u != 0 for u in (ha,hb,b-a))
    p2 = a**3+a-1-a**4/4
    p3 = b**3+b-1-m+m*a**3-b**4/4
    lin = lambda fa,fb: ((b-Y)*fa/ha+(Y-a)*fb/hb)/(b-a)
    ellL = lin(L4(g*a),L4(g*b))
    ellA = lin(ha,hb+m*ha)
    ellT = lin(p2,p3)
    E4 = (Y-a)*(Y-b)*(Y-s)*(Y-y)
    P3 = h-h[4]*E4
    C = DL*L4(g*Y)-ellL*h
    vA = D*ellA*h+RA*C                            # DL*D*v_A
    vT = D*ellT*h+RT*C                            # DL*D*v_tau
    moments = (D*(DL*(Y-1)-2*h),D*(DL*(Y**2/2-Y)-2*h),
               D*(DL*(Y**3/3-Y**2)-4*h/3),D*(DL*(Y**4/4-Y**3)-2*h)+vT)
    literal = DL*(vA-D*h)-sum((P3[j]*moments[j] for j in range(4)),W(0))
    Q6,err = divmod(literal,E4)
    assert not err and literal.degree() == 5 and Q6.degree() == 1
    v = -Q6[0]/Q6[1]                             # actual sixth, never r/g or zero amplitude

    U = W(1)
    for j in (a,b,s,y,v):
        U *= Y-g*j
    x = 1-g
    E = U*(Y-x)
    assert E.degree() == 6 and E.leading_coefficient() == 1
    H = W([hh[j]/g**j for j in range(5)])         # one common physical scale DL
    A = H(r)
    def I(P,k=0):
        return sum((P[j]/(j+k+1) for j in range(P.degree()+1)),z)
    B = I(H)
    assert A != 0 and B == nB
    def J(P,k=0):
        return A*I(P,k)-B*r**k*P(r)
    m4,m5 = J(H,4),J(H,5)
    assert all(J(H,j) == 0 for j in range(4))
    h3,h4 = H[3],H[4]
    e5 = E[5]
    j0,j1,j2,j3 = [J(E,j) for j in range(4)]

    # Ordinary eighth: D8 = E(X)(X^2-pairSum*X+pairProduct).
    # Both P and T are necessary regardless of the actual early silent label.
    def ordinary(pairSum,pairProduct):
        D0 = j2-pairSum*j1+pairProduct*j0
        D1 = j3-pairSum*j2+pairProduct*j1
        return (m4-h4*D0,(e5-pairSum)*m4+m5-h3*D0-h4*D1)

    mid = x-g
    f0 = 4*H(x)-2*H(mid)-2*g*H.derivative()(mid)
    f2 = 2*g**4*h4
    assert f2 != 0
    sig2 = -f0/f2
    assert all(c != 0 for c in ordinary(2*mid,mid**2-g**2*sig2))

    # Ordinary arithmetic eighth: use the true unit-leading gap parent.
    u = Y
    c,d,k = x-g*u,x-2*g*u,1+2*u-u**2
    phi,err = divmod((-2+u+4*u**2-u**3)*H(d)+2*(2+3*u-12*u**2+4*u**3)*H(c)
                     -k*(2+3*u-12*u**2+4*u**3)*H(x),u**2)
    assert not err and phi.degree() == 5 and phi[5] == -8*g**4*h4 != 0
    Q,T = ordinary(c+d,c*d)
    end = k*U(c)+2*U(x)
    assert [f.degree() for f in (Q,T,end)] == [2,2,7]
    assert reduce(lambda a,b:a.gcd(b),(phi,Q,T,end)) == 1

    # Actual silent eighth: it is not in the ordinary product. D7=E(X)(X-c9).
    h = (j1-Y*j0, m4-h4*(j2-Y*j1),
         (e5-Y)*m4+m5-h3*(j2-Y*j1)-h4*(j3-Y*j2))
    assert [f.degree() for f in h] == [1,1,1]
    assert reduce(lambda a,b:a.gcd(b),h) == 1


if __name__ == '__main__':
    start = monotonic()
    d1,d2 = complete_local(1),complete_local(2)
    assert sum(d1.values()) == 4 and sum(d2.values()) == 10
    print('All 14 fibers: F4/F5 full cubic, r gcd linear, actual sixth affine with nonzero slope;',
          'ordinary star 2 nonzero signed values, arithmetic gcd 1, silent eighth gcd 1.',flush=True)
    print(f'Arithmetic front J=0, actual seventh hole, all physical silences excluded ({monotonic()-start:.3f}s).')
