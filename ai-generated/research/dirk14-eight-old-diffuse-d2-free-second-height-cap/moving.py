"""Literal scalar/cardinal rows and the true three-marker determinant."""
from field import K,E,Z,O,Gm,Frame,exact_div

def magnitude(q,z):
    return (-36*q*q*z**3+54*q*q*z*z-18*q*q*z+42*q*z**3-114*q*z*z+36*q*z
            -16*z**3+32*z*z-16*z)

def moving(q,mode="regular"):
    FF=Frame(Z,O)
    m=K(Gm)
    v=E([0,1])
    if mode=="regular":
        A=18*q*q-21*q+8
        B=-324*q**4+1350*q**3-1836*q*q+912*q-128
        C=9*q*q-18*q+8
        z=(B-2*C*m)/(m*m-A*A)
        hz=(-magnitude(q,z)+2*z*(z-1)*(C+m*z))/(216*q)
    else:
        z=m
        if mode=="quadratic":hz=z*z*(z+2)/18
        elif mode=="trapezoidal":hz=z*z/6
        else:hz=z**3/6
    seq=[Z,O,2*O,z]
    marks=[Z,O/6,q,hz]
    k=4*O/3-q
    rows=[[Z],[O/2,O/2],[1-k/2,k,1-k/2]]
    T3=3*v/2
    R0=v/2+(v-1)*k*(1-3*q)/(6*q)
    def mk(points,x,h,T):
        return [FF.primitive(p,x)+h*FF.dot(p,T)for p in FF.cards(points)]
    rz=mk(seq,z,hz,[Z,Z,O,T3(z)])
    assert FF.dot(rz,marks)==hz*R0(z)
    rows.append(rz)
    def Tj(t):return FF.interp(seq[1:], [FF.defj(r,seq[:i+1],t)/marks[i]
                            for i,r in enumerate(rows)if i],v)
    def Rj(t):
        inp=[FF.power(x,t)*h for x,h in zip(seq,marks)]
        return FF.interp(seq[1:],[FF.dot(r,inp)/marks[i]for i,r in enumerate(rows)if i],v)
    T4,R1=Tj(4),Rj(1)
    H=FF.interp(seq,marks,v)
    C=E(FF.hull(seq))
    def cost(P,t5=None):
        e=P.cf(2)+P.cf(3)*T3+P.cf(4)*T4
        if t5 is not None:e=e+P.cf(5)*t5
        return e
    F0=cost(H)-R0
    b0=(v*H).J()-v*H.J()
    b1=cost(v*H)-v*cost(H)-R1+v*R0
    K0=exact_div(H.J()+H*F0,C)
    L=exact_div(b0+H*b1,C)
    e=K0*b1-F0*L
    assert e.deg()==2 and not e.cf(0)
    w=-e.cf(1)/e.cf(2)
    hw=H(w)-K0.cf(0)*C(w)/F0(w)
    assert b0(w)+hw*b1(w)==0
    guards=K0.cf(0),e.cf(1),e.cf(2),F0(w)
    seq.append(w);marks.append(hw)
    rw=mk(seq,w,hw,[Z,Z,O,T3(w),T4(w)])
    assert FF.dot(rw,marks)==hw*R0(w)
    assert FF.dot(rw,[x*h for x,h in zip(seq,marks)])==hw*R1(w)
    rows.append(rw)
    T5,R2=Tj(5),Rj(2)
    Hs=FF.interp(seq,marks,v);Cs=E(FF.hull(seq))
    theta=Hs.cf(4)
    # K(v^j Hs) here v acts on input inside coefficient extraction.
    B01=(v*Hs).J()-v*Hs.J()
    B02=(v*v*Hs).J()-v*v*Hs.J()-theta*((v*Cs).J()-v*Cs.J())
    B11=cost(v*Hs,T5)-v*cost(Hs,T5)-R1+v*R0
    B12=cost(v*v*Hs,T5)-v*v*cost(Hs,T5)-theta*(cost(v*Cs,T5)-v*cost(Cs,T5))-R2+v*v*R0
    zed=B01*B12-B02*B11
    collision=v*v*v*(v-O)*(v-2*O)*(v-z)*(v-w)*(v-w)*(v-w)
    Qf=exact_div(zed,collision)
    assert Qf.deg()<=0
    f=Qf.cf(0)
    return f,z,hz,w,hw,guards
