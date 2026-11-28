"""True nonhole sixth affine reconstruction and visibility-safe signed rears."""
from functools import reduce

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
