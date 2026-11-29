"""Exact conic parametrization and all ordered t=3/4 fibers for u≤9."""
from pathlib import Path
from itertools import combinations
from collections import Counter
import sys,runpy
from flint import fmpq as F,fmpq_poly as P,arb,arb_poly,ctx
assert __debug__
base=Path(__file__).resolve().parents[1]
prior=base/'erk11-quadratic-s-eight-u-nine-mixed'/'replay.py'
api=runpy.run_path(str(prior))
R,Z,O,plus,minus,mul,lin,mod,inv,evalx,it,k0,axis=(api[a] for a in ('R','Z','O','plus','minus','mul','lin','mod','inv','evalx','integrate','r0','axis'))
sys.path.insert(0,str(base/'erk11-quadratic-s-eight-u-nine-live-closure'))
from real_roots import roots

def build(r,y):
    t=R(F(3,4));v,th=1-t*y,1-y
    Y=[O,-O]
    Q=plus(plus([2*(t-2)*a for a in mul(Y,Y)],[3*y*a for a in Y]),[-t*y*y])
    K=mul(Y,[1-y,-O]);H=mul(lin(0),lin(r));QH=mul(Q,H)
    W3=mul(mul(Q,K),lin(v));w=mul(W3,H)
    m=[it(w,j) for j in range(4)]
    D=m[0]*m[2]-m[1]*m[1];S=m[0]*m[3]-m[1]*m[2];T=m[1]*m[3]-m[2]*m[2]
    sg,tau=S/D,T/D
    hull=mul(w,[tau,-sg,O]);Lag=[sum((hull[k]/(k-j) for k in range(j+1,10)),Z) for j in range(9)]
    Wd=mul(K,mul([v,-O],[2-y,R(-2)]))
    def prim(a):return [Z]+[z/(i+1) for i,z in enumerate(a)]
    def back(a):return minus([it(a)],prim(a))
    Jd=back(Wd)
    c=t**3*(6*t*t-15*t+10)
    A=evalx(Lag,th)/(1-th);B=(evalx(Lag,v)*c/(1-v)-A)/(v-th)
    Rg=mul([y**5/60,-y**5/60],[A-th*B,B])
    ell=mod(mul(inv(mod(mul(Lag,Wd),Q),Q),plus(mul(Lag,Jd),Rg)),Q)
    J=minus(Jd,mul(ell,Wd));J3=back(W3);Jb=back(J)
    I=prim(QH);I1=prim(mul(Q,lin(0)))
    assert evalx(I1,r)==0
    a,b=it(mul(Jb,QH)),it(mul(J3,QH))
    c,d=it(mul(Jb,I1)),it(mul(J3,I1))
    h0,h1=[it(mul(J,H),j) for j in range(2)]
    z1=(m[1]*a-h1*b,h0*b-m[0]*a)
    q=mul(W3,QH);mu=it(mul(I,W3));f=it(mul(J,I));n=mul(J,QH)
    z3=(it(q,1)*f-mu*it(n,1),mu*it(n)-it(q)*f)
    def norm(z):
        a,b=z
        return (a*a+sg*a*b+tau*b*b).p
    tests=((a*d-c*b).p,norm(z1),norm(z3),(z1[0]*z3[1]-z1[1]*z3[0]).p)
    return ([axis(p,0) for p in tests],(z1,z3),(D,S,T),Q)

def strict_square(Q,seven):
    X=arb_poly([0,1]);hull=Q
    for x in seven:hull=hull*(X-x)
    assert hull.degree()==9
    d=hull.derivative();L=arb_poly([sum(hull[k]/(k-j) for k in range(j+1,10)) for j in range(9)])
    q0,q1,q2=Q.coeffs();disc=q1*q1-4*q0*q2
    assert disc>0 and not q2.contains(0)
    dn=disc.sqrt()
    sites=seven+[(-q1+e*dn)/(2*q2) for e in (-1,1)]
    assert all(not (x-z).contains(0) for x,z in combinations(sites,2))
    li,di=[L(s) for s in sites],[d(s) for s in sites]
    assert all(not p.contains(0) for p in li+di)
    ww=[p/q for p,q in zip(li,di)]
    assert all(not w.contains(0) for w in ww)
    n=sum(bool(w<0) for w in ww)
    if n not in (1,2):return 'inertia',n
    r,s=seven[1:3]
    def prim(n):return arb_poly([0]*(1+n)+[a/(j+1+n) for j,a in enumerate(Q.coeffs())])
    fr=-prim(2)(r);fs=r*prim(1)(s)-prim(2)(s)
    a=fr*li[1]/r;b=(fs*li[2]/s-a)/(s-r)
    sq=sum((x*(a+b*(x-r)))**2/l/d for x,l,d in zip(sites,li,di))
    assert not sq.contains(0)
    return 'square','+' if sq>0 else '-'

def main():
    base_r=F(3,4);k=R(k0)
    def conic(r,y):return 5*(6*r*r-16*r+12)+24*y*(2*r-3)+18*y*y
    a=(9*k-1)/(6*(k+1)*(3*k+5));r=base_r+a;y=base_r+k*a
    assert conic(r,y)==0
    assert conic(R(base_r),R(F(5,4)))==0
    vertical,*_=build(R(base_r),R(F(5,4)))
    assert vertical[1].gcd(vertical[2]).gcd(vertical[3])==1
    print('The distinct vertical point r=3/4,y=5/4 has exact gcd 1.')
    T,g,ms,Q=build(r,y)
    assert [z.degree() for z in T]==[68,132,160,134]
    x=P([0,1]);positive=x*x*9+14*x+9
    assert T[0].gcd(T[1])==(positive/9)**3
    z=T[1].gcd(T[2]).gcd(T[3]);res,rem=divmod(z,(positive/9)**6)
    assert not rem and res.degree()==100 and res.gcd(res.derivative())==1
    ax=lambda p:axis(p,0)
    assert res.gcd((x+1)*(3*x+5)*(9*x-1)*ax(ms[0].p))==1
    print('Adjacent factor is the strictly positive quadratic cubed; uniform factor is its sixth power times squarefree degree100.')
    ctx.prec=768
    rr=roots(res.numer());assert len(rr)==14
    def ev(a,x):
        p,q=[arb_poly(ax(b).coeffs())(x) for b in (a.p,a.q)]
        assert not q.contains(0)
        return p/q
    counts=Counter()
    for j,kk in enumerate(rr):
        r1,y1=ev(r,kk),ev(y,kk);v,th=1-3*y1/4,1-y1
        D,S,T=[ev(d,kk) for d in ms]
        assert not D.contains(0)
        sg,tau=S/D,T/D;d=sg*sg-4*tau
        assert d>0
        qa=arb_poly([ev(q,kk) for q in Q])
        for e in (-1,1):
            s=(sg+e*d.sqrt())/2;u=sg-s
            cand=[ev(a,kk)+s*ev(b,kk) for a,b in g]
            strict=next((v for v in cand if not v.contains(0)),None)
            if strict is not None: verdict=('affine','+' if strict>0 else '-')
            else: verdict=strict_square(qa,[arb(0),r1,s,u,v,th,arb(1)])
            counts[verdict[0]]+=1
            print(f'Real width {j}, order {e:+}: {verdict[0]} {verdict[1]}.')
    assert counts=={'affine':14,'square':7,'inertia':7}
    print('All 28 ordered real boxes strictly excluded: 14 affine, 7 paid square, 7 weight inertia.')

if __name__=='__main__':main()
