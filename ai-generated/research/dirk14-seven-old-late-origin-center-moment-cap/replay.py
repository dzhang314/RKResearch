"""Exact guarded two-branch center-family cap; only a quadratic field is needed."""
import sympy as S
from sympy.polys.rings import ring

K=S.QQ.algebraic_field(S.sqrt(114))
R,Y=ring("Y",K)
O,Z=K.one,K.zero
q=lambda a,b=1:K.from_sympy(S.Rational(a,b))
I=lambda f:sum((a/(2*i+1) for (i,),a in f.items()),Z)
a=q(3,7)
s=q(15,13)
t=q(45,143)
A=Y*(Y-1)*(Y-a)
B=(Y-1)**2*(Y-q(1,7))
gate=143*Y**2-126*Y+15

def sign(v):
    w=list(v.to_list())
    b,c=([0]*(2-len(w))+w)
    if c==0:return int(b>0)-int(b<0)
    if b==0:return int(c>0)-int(c<0)
    if (b>0)==(c>0):return 1 if b>0 else -1
    d=c*c-114*b*b
    assert d
    return (1 if c>0 else -1)*(1 if d>0 else -1)

def M(V):
    # Integrate V(T) times the monic quadratic quotient
    # P(T)/(T-r), expressed as a polynomial in r=Y.
    return I(V*Y**2)+(Y-s)*I(V*Y)+(Y**2-s*Y+t)*I(V)

def trace(P,up,dn):
    inv,u,gcd=dn.gcdex(P)
    assert inv*dn+u*P==gcd==R.one
    poly=(inv*up)%P
    return 3*poly.get((0,),Z)+s*poly.get((1,),Z)+(s*s-2*t)*poly.get((2,),Z)

def replay():
    # The two center moment equations determine the cubic's
    # nonconstant coefficients uniquely.
    assert not I(A) and not I(B)
    assert I(A*Y**2)*I(B*Y)-I(A*Y)*I(B*Y**2)
    assert all(not I(T*(Y**3-s*Y**2+t*Y)) for T in (A,B))
    w=Y*(Y-1)**3
    den=I(w)
    assert den and M(w)==gate*(den/143)
    th=M(A)
    # The normalized primitive and supported parity identities
    # can be checked as plain coefficient equalities.
    U=Y
    z0=(1-U**2)*U*(U**2-a)
    z1=U*z0
    p0=-(U**2-1)**2*(U**2-q(1,7))/6
    p1=-U**3*(U**2-1)**2/7
    assert p0.diff(0)==z0 and p1.diff(0)==z1
    assert not any(f(x) for f in (p0,p1) for x in (-1,1))
    assert U*p1-U**2*p0==U**2*(U**2-1)**3/42

    for k in (-1,1):
        r=(q(63)+k*4*K.unit)/143
        assert not gate(r)
        q2=Y**2+(r-s)*Y+(r*r-s*r+t)
        P=(Y-r)*q2
        assert q2(r) and not I(A*P) and not I(B*P)
        assert not I(w*q2)
        rbox,boxes=(
            ((q(14,100),q(15,100)),((q(1,5),q(1,4)),(q(39,50),q(4,5))))
            if k==-1 else
            ((q(73,100),q(75,100)),((q(1,100),q(1,25)),(q(3,8),q(21,50)))))
        assert sign(r-rbox[0])==sign(rbox[1]-r)==1
        assert sign(q2(boxes[0][0]))==sign(q2(boxes[1][1]))==1
        assert sign(q2(boxes[0][1]))==sign(q2(boxes[1][0]))==-1
        assert all(P(v) for v in (Z,O,a,q(1,25),q(9,25),q(3,5)))
        assert sign(r)==sign(O-r)==1

        H=U*(U**2-1)*(U**2-a)*R.from_dict({(2*j,):v for (j,),v in P.items()})
        assert H.gcd(H.diff(0))==R.one
        W=sum((v*sum((U**(j-i-1)/(i+1) for i in range(0,j,2)),R.zero)
               for (j,),v in H.items() if j),R.zero)
        assert H.gcd(W)==R.one
        d=P.diff(0)*th
        a0=trace(P,M(Y*B),6*Y*d)
        a1=trace(P,M(Y**2*(Y-1)**2),7*d)
        assert a0 and a1
        assert sign(a0)==sign(a1)==-k
        print("Branch",k,": separated proper roots and unit cardinal weights; two live trace signs",sign(a0),sign(a1))
    print("The full centered moment cubic family is excluded at order twelve under local D1.")
    print("No D2 tie, no fixed mass split, and no assumed order of the later five arms.")

if __name__=="__main__":
    replay()
