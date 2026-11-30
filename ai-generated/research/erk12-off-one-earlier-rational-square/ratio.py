"""One-dimensional true low-gate parameterization, fixing rational x and y."""
from entry import *
def design(x,y,e,C):
    h=[0]+list(map(C,RAD))
    U=mul(nod([0,0,e]),[21*e*e/180,-59*e/180,C(QF(36,180))])
    V=mul(nod([0,0,e]),[0,-2*e/90,C(QF(3,90))])
    J=add(xy(U,ev(deriv(V),x)),xy(V,-ev(deriv(U),x)))
    hx,hy=ev(J,x),ev(J,y)
    rho=hy/hx
    Xy=nod([0,e,y]);Yx=nod([0,e,x])
    f2=add(xy(Xy,-1/ev(Xy,x)),xy(Yx,-rho/ev(Yx,y)))
    Z=mul(Xy,[-x,1])
    f=[Z,[0]+Z,f2]
    E=[ev(int0(a),e)for a in f]
    g1=add(xy(Z,E[1]),xy(f[1],-E[0]))
    g2=add(xy(f2,E[1]),xy(f[1],-E[2]))
    co=list(map(int0,(g1,g2)))
    fn=lambda p:[(y*ev(p,x)-x*ev(p,y)/rho)/(y-x),(ev(p,y)/rho-ev(p,x))/(y-x)]
    A=list(map(fn,co))
    eq=add(mul(co[0],A[1]),xy(mul(co[1],A[0]),-1))
    g,d=pdiv(eq,Z)
    return dict(x=x,y=y,e=e,h=h,rho=rho,Z=Z,E=E,g=g,rem=d,U=co,A=A,V=J,
                oldx=hx,oldy=hy)

def recover(P,b):
    x,y,e,h,rho=[P[k]for k in ('x','y','e','h','rho')]
    s=ev(P['U'][0],b)/ev(P['A'][0],b)
    pts=[x,y,b]
    vals=[ev(h,x),ev(h,y)/rho,ev(h,b)/s]
    F=[0]*3
    for j,u in enumerate(pts):
        p=nod([v for i,v in enumerate(pts)if i!=j])
        F=add(F,xy(p,vals[j]/ev(p,u)))
    return xy(F,1/F[-1]),s

