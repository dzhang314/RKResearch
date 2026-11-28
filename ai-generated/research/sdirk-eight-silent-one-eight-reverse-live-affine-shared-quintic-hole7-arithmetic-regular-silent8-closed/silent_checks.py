"""True nonhole sixth affine reconstruction and actual silent-eighth reads."""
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

def signed(K,W,g,r,a,b,s,y,t,D,RA,RT,delta,nb,hh,c):
    v=literal_sixth(K,W,g,r,a,b,s,y,t,D,RA,RT,delta,nb,hh)
    X=W.gen()
    H=W([hh[j]/g**j for j in range(5)])
    A=H(r)
    z=K(0)
    def I(P,j=0):
        return sum((P[i]/(i+j+1) for i in range(P.degree()+1)),z)
    B=I(H)
    assert A!=0 and B==nb and B!=0
    def J(P,j=0):
        return A*I(P,j)-B*r**j*P(r)
    assert all(J(H,j)==0 for j in range(4))
    h3,h4=H[3],H[4]
    m4,m5=J(H,4),J(H,5)
    x=1-g
    N4=W(1)
    for peg in (a,b,s,y):
        N4*=X-g*peg
    E=N4*(X-x)*(X-c)
    j0,j1,j2,j3=[J(E,i) for i in range(4)]
    rows=((-j0,j1),(h4*j1,m4-h4*j2),
          (-m4+h3*j1+h4*j2,E[5]*m4+m5-h3*j2-h4*j3),
          (-H(c)*N4(c)-H(x)*N4(x),c*H(c)*N4(c)+x*H(x)*N4(x)))
    # The three signed rows are necessary independent of the physical sixth
    # clock; the fourth is the actual ordinary terminal-weight read.
    d01=rows[0][0]*rows[1][1]-rows[1][0]*rows[0][1]
    tests=[i*(g*v)+j for i,j in rows]
    return d01,tests
