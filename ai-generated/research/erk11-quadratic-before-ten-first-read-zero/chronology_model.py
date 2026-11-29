"""Exact shared charge-difference equations on a rational width chart."""
from pathlib import Path
import runpy
from flint import fmpq as F, fmpq_poly as P
assert __debug__
base=Path(__file__).resolve().parents[1]
api=runpy.run_path(str(base/'erk11-quadratic-s-eight-u-nine-mixed'/'replay.py'))
R,Z,O,plus,minus,mul,lin,mod,inv,evalx,it,r0,y0,axis=(api[k] for k in ('R','Z','O','plus','minus','mul','lin','mod','inv','evalx','integrate','r0','s0','axis'))
def build(r,y,t):
    Y=[O,-O];Y2=mul(Y,Y)
    Q=plus(plus([2*(t-2)*a for a in Y2],[3*y*a for a in Y]),[-t*y*y])
    v,h=1-t*y,1-y
    K=mul(Y,[1-y,-O]);H=mul(lin(0),lin(r));QH=mul(Q,H)
    W3=mul(mul(Q,K),lin(v));w=mul(W3,H)
    m=[it(w,j) for j in range(4)]
    D=m[0]*m[2]-m[1]*m[1];S=m[0]*m[3]-m[1]*m[2];T=m[1]*m[3]-m[2]*m[2]
    sig,tau=S/D,T/D
    hull=mul(w,[tau,-sig,O])
    L=[sum((hull[k]/(k-j) for k in range(j+1,10)),Z) for j in range(9)]
    W1=mul(K,K);Wd=mul(K,mul([v,-O],[2-y,R(-2)]))
    def prim(a):return [Z]+[z/(i+1) for i,z in enumerate(a)]
    def back(a):return minus([it(a)],prim(a))
    Jd=back(Wd)
    assert plus(plus([2*z for z in Jd],back(W1)),mul(lin(v),W1))==[]
    c=t**3*(6*t*t-15*t+10)
    a=evalx(L,h)/(1-h);b=(evalx(L,v)*c/(1-v)-a)/(v-h)
    Rg=mul([y**5/60,-y**5/60],[a-h*b,b])
    ell=mod(mul(inv(mod(mul(L,Wd),Q),Q),plus(mul(L,Jd),Rg)),Q)
    assert len(ell)<=2
    J=minus(Jd,mul(ell,Wd));J3=back(W3);Jb=back(J)
    I1=prim(mul(Q,lin(0)));I=prim(QH)
    assert evalx(I1,r)==0
    a,b=it(mul(Jb,QH)),it(mul(J3,QH))
    c,d=it(mul(Jb,I1)),it(mul(J3,I1))
    am,bm=m[1],-m[0];an,bn=it(mul(J,H),1),-it(mul(J,H))
    def charge_test(a,b):return (am*a-an*b,bm*a-bn*b)
    z1=charge_test(a,b);z2=charge_test(c,d)
    l=(a*d-c*b).p
    q=mul(W3,QH);mu=it(mul(I,W3));f=it(mul(J,I));nz=mul(J,QH)
    z3=(it(q,1)*f-mu*it(nz,1),mu*it(nz)-it(q)*f)
    def norm(w):
        a,b=w
        return (a*a+sig*a*b+tau*b*b).p
    def cross(u,v):return u[0]*v[1]-u[1]*v[0]
    assert cross(z1,z2)==(am*(-bn)-(-an)*bm)*(a*d-c*b)
    tests=[l,norm(z1),norm(z2),norm(z3),cross(z1,z3).p,cross(z2,z3).p]
    return tests,(z1,z2,z3),(D,S,T),Q
