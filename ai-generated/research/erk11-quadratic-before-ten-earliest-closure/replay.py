"""Actual charge-difference gates, and universal real E=0 exclusion for u≤9."""
from pathlib import Path
from collections import Counter
import runpy
import sys
from flint import fmpq as F, fmpq_poly as P, arb,arb_poly,ctx
assert __debug__
base=Path(__file__).resolve().parents[1]
api=runpy.run_path(str(base/'erk11-quadratic-s-eight-u-nine-mixed'/'replay.py'))
R,Z,O,plus,minus,mul,lin,mod,inv,evalx,it,r0,y0,axis=(api[k] for k in ('R','Z','O','plus','minus','mul','lin','mod','inv','evalx','integrate','r0','s0','axis'))
def build(early):
    Y=[O,-O];Y2=mul(Y,Y)
    if early:
        r=y=R(F(3,4));t=R(r0)
        Q=plus(plus([2*(t-2)*a for a in Y2],[3*y*a for a in Y]),[-t*y*y])
    else:
        r,y=R(r0),R(y0)
        a=6*r*r-16*r+12
        E=a-6*y*y; N=2*a+6*y*(2*r-3);t=N/E
        Q=plus(plus([12*(2*r-3+2*y)*a for a in Y2],[3*E*a for a in Y]),[-N*y])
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

def main():
    tgt=base/'erk11-quadratic-s-eight-u-nine-live-closure'
    sys.path.insert(0,str(tgt))
    common=runpy.run_path(str(tgt/'replay.py'))
    strict_main=common['strict_main'];roots=common['roots']
    raw,z,ms,Q=build(True)
    ax=lambda f:axis(f,0)
    tests=list(map(ax,raw))
    assert [p.degree() for p in tests]==[13,24,24,30,25,25]
    assert tests[0].gcd(tests[1])==1
    print('Adjacent r=6,s=7: exact earliest degree-13/24 pair has gcd 1.')
    g=tests[1].gcd(tests[3]).gcd(tests[4]);t=P([0,1])
    assert g.degree()==20 and g.gcd(g.derivative())==1
    assert g.gcd(ax(ms[0].p)*t*(t-1)*(t-2)*(4*t-3))==1
    print('Without adjacency: exact degrees 24,30,25 with squarefree gcd degree 20, coprime to all listed boundary guards.')
    ctx.prec=512
    rs=roots(g.numer());assert len(rs)==10
    def ev(w,x):
        a,b=[arb_poly(list(ax(k)))(x) for k in (w.p,w.q)]
        assert not b.contains(0)
        return a/b
    counts=Counter()
    for i,v in enumerate(rs):
        D,S,T=[ev(k,v) for k in ms]
        assert not D.contains(0)
        a,b=S/D,T/D
        dis=a*a-4*b
        assert dis>0 and all(not q.contains(0) for q in (v,v-1,v-2,4*v-3))
        for e in (-1,1):
            s=(a+e*dis.sqrt())/2;u=a-s
            hits=[ev(row[0],v)+s*ev(row[1],v) for row in (z[0],z[2])]
            good=[w for w in hits if not w.contains(0)]
            if good:
                counts['affine']+=1
                print(f'Real width {i}, order {e:+}: affine '+('+' if good[0]>0 else '-'))
                continue
            q=arb_poly([ev(x,v) for x in Q]);zz=[arb(0),arb(F(3,4)),s,u,1-v*3/4,arb(F(1,4)),arb(1)]
            from itertools import combinations
            assert all(not (x-y).contains(0) for x,y in combinations(zz,2))
            k,sgn=strict_main(q,zz,v);counts[k]+=1
            print(f'Real width {i}, order {e:+}: {k} {sgn}')
    assert counts=={'affine':10,'ratio':5,'inertia':5}
    print('All 20 ordered boxes are excluded (10 affine, 5 ratio, 5 inertia).')

if __name__=='__main__':main()
