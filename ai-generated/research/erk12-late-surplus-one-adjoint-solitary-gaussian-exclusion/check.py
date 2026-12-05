"""Exact universal source-row identities on the four active normalized clean clocks."""
import sympy as S
from math import prod
x,y,v=S.symbols('x y v')
def quartic(z,w,sites,values):
    n=len(sites)
    moments=[z*z/2+2*w,z**3/3+4*w/3,z**4/4+(2-z)*w]
    V=S.Matrix([[a**j for a in sites] for j in range(1,n+1)])
    assert not S.factor(V.det()-prod(sites)*prod(b-a for i,a in enumerate(sites) for b in sites[i+1:]))
    coeff=V.inv()*S.Matrix(moments[:n])
    H=S.factor(2*(1-z)*w+sum(t*(a-2)*w0 for a,w0,t in zip(sites,values,coeff)))
    K=S.factor(sum(t*a**4 for t,a in zip(coeff,sites))-z**5/5)
    return H,K
def main():
    a,b=S.Integer(1),S.Integer(2);q=a/4;vx=x*x*(x-2)/4
    hx,kx=quartic(x,vx,[a,b],[-q,a])
    assert not S.factor(hx+x*x*(x-1)*(6*x-13)/12)
    assert not S.factor(kx+x*x*(3*x**3-25*x+25)/15)
    points=[(a,4*a/5),(b,-8*a/5),(x,S.factor((kx-4*hx/5)/vx))]
    P=sum(w*prod((y-u)/(t-u) for u,_ in points if u!=t) for t,w in points)
    assert not S.factor(P+4*(y*y-2)/5)
    hy,ky=quartic(y,v,[a,b,x],[-q,a,vx])
    assert not S.factor(ky-4*hy/5-P*v-(x-y)*(y-2)*(y**3-2*y*y-4*v)/5)
    print('Positive-degree moment determinants, true third-clock fifth defect, and clean quartic interpolant checked over Q.')
    print('Fourth active equation factors as (x-y)(y-2)(y^3-2y^2-4v)/5, contradicting the earlier required nonzero discrepancy.')
if __name__=='__main__':main()
