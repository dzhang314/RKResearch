"""True nonhole sixth affine reconstruction, never a zero-amplitude sixth."""
def literal_sixth(K,W,g,r,a,b,s,y,t,D,RA,RT,DL,nB,hh):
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

    return v
