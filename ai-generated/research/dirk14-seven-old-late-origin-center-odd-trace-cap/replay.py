"""Exact nonvanishing odd trace when the even center moment is unrestricted."""
import sympy as S
from sympy.polys.rings import ring

F=S.QQ.frac_field("R")
R,=F.gens
C,Y=ring("Y",F)
Z,O=F.zero,F.one
q=lambda a,b=1:F.convert(S.QQ(a,b))
I=lambda f:sum((v/(2*i+1) for (i,),v in f.items()),Z)
a=q(3,7)
A=Y*(Y-1)*(Y-a)
B=Y*(Y-1)**3
V=Y**2*(Y-1)**2


def replay():
    t0=I(A*Y**2)/I(A*Y)
    t1=-I(A*Y**3)/I(A*Y)
    assert I(A)==Z and t0==q(10,11) and t1==-q(105,143)
    numerator=R**2+q(3,11)*R+q(15,143)+t1
    assert numerator.numer(S.QQ(7,11))/numerator.denom(S.QQ(7,11))==S.QQ(-80,1573)
    s=numerator/(R+q(3,11)-t0)
    t=t0*s+t1
    assert s==(143*R**2+39*R-90)/(143*R-91)
    Q=Y**2+(R-s)*Y+(R*R-s*R+t)
    P=(Y-R)*Q
    assert I(A*P)==I(B*Q)==Z
    m=lambda f:I(f*Y**2)+(Y-s)*I(f*Y)+(Y**2-s*Y+t)*I(f)
    dn=7*P.diff(0)*m(A)
    iv,u,g=dn.gcdex(P)
    assert iv*dn+u*P==g==C.one
    poly=(iv*m(V))%P
    trace=3*poly.get((0,),Z)+s*poly.get((1,),Z)+(s*s-2*t)*poly.get((2,),Z)
    c=6292*R**2-5720*R+580
    n=4719*R-3003
    assert trace*c==n and n==429*(11*R-7)
    print("Exact scalar and fourth contact leave s(R), with R=7/11 rejected undivided.")
    print("Cross-multiplied odd trace: (6292 R^2 - 5720 R + 580) T = 429 (11 R - 7).")
    print("All guarded local-D1 center-pair charts with first square 3/7 are excluded at order twelve.")
    print("No even center moment or D2 tie imposed.")

if __name__=="__main__":
    replay()
