"""A genuinely moving paired radius; every guard is a rational polynomial sign check."""
from functools import reduce
from math import comb
from operator import mul
import sympy as S

q=S.Rational
a,Y,X=S.symbols("a Y X")
a0,a1=q(23,75),q(8,25)
b,c=q(9,121),q(1,9)
M=lambda p:sum(v/(2*j+1)for (j,),v in S.Poly(S.cancel(p),Y).terms())
P=(Y-b)*(Y-c)
F0=Y*(Y-1)*P*(Y-a)
delta=S.factor(M(Y*F0)/M(F0))
V=P*(Y-delta)
J0=-(Y-1)**2*(2*Y+1-3*a)/12
m=M(Y*(1-Y)*(Y-a))
eta=-M(V*J0)
center=S.factor(M(V)*m/eta)
H=F0*(Y-delta)
Err=S.factor(M(Y*H))

def bcoeff(p):
    A=S.Poly(p,a)
    d=A.degree()
    assert d>=0
    f=S.Poly(A.as_expr().subs(a,a0+(a1-a0)*a).expand(),a)
    return [sum(f.nth(j)*q(comb(k,j),comb(d,j))for j in range(k+1))for k in range(d+1)]

def sign(p):
    n,d=S.cancel(p).as_numer_denom()
    v,w=bcoeff(n),bcoeff(d)
    vs=lambda l:1 if all(x>0 for x in l)else(-1 if all(x<0 for x in l)else 0)
    sn,sd=vs(v),vs(w)
    assert sn and sd
    return sn*sd

def geometry():
    assert not S.cancel(delta-(45331*a-32195)/(143*(477*a-317)))
    assert not S.cancel(center+39*(7*a-3)*(419903*a-112471)/(1190*(47619*a*a-62446*a+20363)))
    assert not S.cancel(M(H)) and not S.cancel(M(V)*m+center*M(V*J0))
    assert sign(M(F0))==-1 and sign(eta)==-1
    for f in [delta-q(7,10),q(4,5)-delta,center-q(1,20),q(1,8)-center]:
        assert sign(f)==1
    assert 0<q(1,8)**2<q(1,25)<b<c<a0<a1<q(9,25)<q(3,5)<q(7,10)<q(4,5)<1
    y=[S.S(0),S.S(1),a,b,c,delta]
    w=[]
    for i,x in enumerate(y):
        N=reduce(mul,(Y-z for k,z in enumerate(y)if k!=i),S.S(1))
        D=reduce(mul,(x-z for k,z in enumerate(y)if k!=i),S.S(1))
        w.append(S.factor(M(N)/D))
    ws=[sign(f)for f in w]
    assert all(ws)
    assert all(not S.cancel(sum(h*z**j for h,z in zip(w,y))-q(1,2*j+1))for j in range(7))
    assert sign(Err)==-1 and sign(S.diff(Err,a))==1
    assert not S.cancel(q(1,15)-sum(k*x**7 for k,x in zip(w,y))-Err)
    x0=(1-center)/2
    Sig=[X*(X-1)*(X**i-q(6,(i+2)*(i+3)))for i in range(1,4)]
    B=S.Matrix([[p.subs(X,x)for x in [q(1,5),q(2,5),a]]for p in Sig])
    f=12*a*(a-1)*(4*a-3)*(5*a-2)*(5*a-1)/1953125
    assert not S.cancel(B.det()-f)
    assert sign(x0-q(2,5))==1 and sign(q(3,4)-x0)==1
    assert delta.subs(a,q(25,81))==q(965,1287) and center.subs(a,q(25,81))==q(5902,70455)
    print("Uniform original scalar geometry and live signed cardinal weights, signs by squared site",ws,flush=True)
    print("Literal centered moving pair and primitive pivot guarded; degree-14 scalar defect strictly varies.",flush=True)
    return y,w

def eval_radius(r):
    x=q(str(r))**2
    assert a0<=x<=a1
    return delta.subs(a,x),center.subs(a,x)

if __name__=="__main__":
    geometry()
