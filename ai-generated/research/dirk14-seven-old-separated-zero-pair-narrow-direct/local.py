"""An actual exact late raw block, with no completed tableau claim."""
from chart import build,q
from fourth_h import derive
from fractions import Fraction
import sympy as S

def check():
    y,z,v,w=q(1,3),q(2,3),q(4,7),q(3,7)
    ee,(K,V,F,H,u,dd,κ,R,sol,ratio,P,Ut)=build(y,z,q(5,9),q(-5,9),q(0),q(0),q(1),bool)
    assert V==v and all(ee)  # local feasibility is not a global scalar witness.
    co_site=u
    x=(1+u)/2
    p1,p2,p3,p4,pd=derive()
    sy,sz=S.symbols("y z")
    r=S.Rational
    def spec(p,t):
        return S.factor(sum(c.as_expr().subs({sy:r(str(y/x)),sz:r(str(z/x))})*r(str(t))**i
                            for (i,),c in p.items()))
    y1,z1,v1,w1=[t/x for t in (y,z,v,w)]
    A,B,C,ds=[spec(p,w1)for p in (p2,p3,p4,pd)]
    assert A and B and C and ds>0 and ds==B*B+4*A*C
    ext=S.sqrt(ds)
    K2=S.QQ.algebraic_field(ext)
    assert K2.mod.degree()==2
    O,Z=K2.one,K2.zero
    E=lambda a:K2.from_sympy(S.Rational(str(a)))
    conv=lambda t:K2.from_sympy(t)
    Rv=lambda p,t:sum((a*(t**i if i else O)for i,a in enumerate(p)),Z)
    real=[w,v,z,y,x]
    sites=list(map(E,real))
    dH=[i*a for i,a in enumerate(H)if i]
    U=[2*t-1 for t in real]
    b=[E(K.val(κ,u0)/K.val(dH,u0))for u0 in U[:-1]]+[-O]
    assert all(b)
    sp=[spec(p1,t)for t in (y1,z1,v1)]
    hy,hz,hv=map(conv,sp)
    assert [E(p/(x*x*x))for p in ratio]==[hy,hz,hv]
    xx=E(x)
    yy,zz,vv,ww=map(E,(y1,z1,v1,w1))
    a3=2*(3*O-yy)*(O-yy)/3
    # The actual D3/h linear ratio from the y and z columns.
    Iy=lambda u,a,b:-u*u*(u*u-2*u*(a+b)+6*a*b)/12
    ly=(O-yy)*(2*O+2*yy-yy*yy)
    lz=(O+yy+zz)*a3-Iy(zz,yy,O)/hz
    d3=lambda t:xx*(ly+(lz-ly)*(t/xx-yy)/(zz-yy))
    qw=(ww-yy)*(ww-zz)*(ww-vv)
    v0=spec(p1,w1)
    allsign=[]
    for i in (1,-1):
        t0=(conv(B)+i*K2.unit)/(2*conv(C))
        assert conv(A)+t0*conv(B)-t0*t0*conv(C)==Z
        hw=conv(v0)+t0*qw
        assert hw
        hh=[xx**3*t for t in (hw,hv,hz,hy)]+[xx**3/2]
        n=[[Z]*(i+1)for i in range(5)]
        n[-1][-1]=xx
        for j,u0 in enumerate(sites[:-1]):
            f=2*hh[j]/(xx*xx)
            mom=[u0-f,u0*u0/2-xx*f,u0**3/3+a3*hh[j]-xx**2*f,
                        u0**4/4+d3(u0)*hh[j]-xx**3*f]
            xs=sites[j:-1]
            n[-1][j]=b[j]*f/b[-1]
            for i,x0 in enumerate(xs):
                es=[u for k,u in enumerate(xs)if k!=i]
                p=[O]
                for u in es:
                    p=[-u*(p[k]if k<len(p)else Z)+(p[k-1]if k else Z)
                       for k in range(len(p)+1)]
                coef=sum((a*m for a,m in zip(p,mom)),Z)/Rv(p,x0)
                n[j+i][j]=b[j]*coef/b[j+i]
        d=[Z,Z,Z,Z,b[-1]*xx*xx/2]
        h=[sum((d[i]*n[i][j]for i in range(j,5)),Z)for j in range(5)]
        assert h==[u*v for u,v in zip(b,hh)]
        g=[sum((h[i]*n[i][j]for i in range(j,5)),Z)for j in range(5)]
        lm=[g[j]/h[j]for j in (3,2)]
        assert all(g[j]==h[j]*(lm[0]+(lm[1]-lm[0])*(sites[j]-sites[3])/(sites[2]-sites[3]))
                   for j in range(4))
        for j,u0 in enumerate(sites):
            for k in range(4):
                m=sum((b[i]*(sites[i]**k if k else O)*n[i][j]for i in range(j,5)),Z)
                f=m-b[j]*u0**(k+1)/(k+1)
                if k==0:assert f==Z
                if k==1:assert f==d[j]
                if k==2:assert f==(a3*h[j]if j<4 else 2*b[j]*u0**3/3)
                if k==3:assert f==(d3(u0)*h[j]if j<4 else 3*b[j]*u0**4/4)
        h_at_w=K.val(R,U[0])/((U[0]-co_site)*K.val(κ,U[0]))
        assert E(h_at_w)!=hh[0]
        allsign.append(int(S.sign(K2.to_sympy(hw))))
    print("Two literal exact real local late raw blocks pay D0,d,D2,D3,h,g through all four ordinary columns.",
          flush=True)
    print("Both independent fourth marker values are nonzero and differ from the fixed global rational cofactor at this seed.",
          allsign,flush=True)
