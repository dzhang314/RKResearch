"""Exact complete real fourth-truthful-site elimination; no coefficient fixture."""
import argparse
from itertools import permutations
from math import comb,factorial,prod
from multiprocessing import get_context
from pathlib import Path
import runpy
from flint import fmpz,fmpq,fmpz_poly,fmpq_poly,nmod_poly,fq_default_ctx

HERE=Path(__file__).resolve().parent
U=V=None
nu=nv=0
def source():
    sec=runpy.run_path(str(HERE.parent/'erk12-twenty-f8-movable-old-r-fourth-spike'/'verify.py'))
    norm=sec['qnorm']
    c,fs=norm.factor()
    assert norm==c*prod(f**a for f,a in fs)
    live=next(f for f,a in fs if f.degrees()==(156,156))
    p,s=sec['Pctx'].gens()
    A=live.compose(p+s,p*s); B=sec['C']
    assert A.degrees()==(168,168) and B.degrees()==(36,48)
    return A,B,sec['source']

def coeff(f):
    c=f.to_dict()
    m,d=f.degrees()
    return [fmpz_poly([c.get((i,j),0)for j in range(d+1)])for i in range(m+1)]

def ev(j):
    A=fmpz_poly([f(j)for f in U])
    B=fmpz_poly([f(j)for f in V])
    assert A.degree()==nu and B.degree()==nv
    return j,int(A.resultant(B))

def interpolate(A,B,workers=4):
    global U,V,nu,nv
    U,V=map(coeff,(A,B))
    nu,nv=len(U)-1,len(V)-1
    bound=nu*B.degrees()[1]+nv*A.degrees()[1]
    assert bound==14112
    offset,N=-7056,14113
    use=[x for x in range(offset,offset+N+1) if U[-1](x) and V[-1](x)]
    holes=sorted(set(range(offset,offset+N+1))-set(use))
    assert len(use)==bound+1 and holes==[0]
    if workers:
        with get_context('fork').Pool(workers) as pool:
            vals=list(pool.imap_unordered(ev,use,chunksize=6))
    else:
        vals=[ev(x)for x in use]
    vals.sort()
    assert [x for x,y in vals]==use
    poly=[]
    for x,y in vals:
        i=x-offset
        c=comb(N,i)*(-1)**(N-i)*prod(x-h for h in holes)
        poly.append((fmpz_poly([-x,1]),fmpz_poly([fmpz(y)*c])))
    del vals
    while len(poly)>1:
        nxt=[]
        for i in range(0,len(poly)-1,2):
            a,u=poly[i];b,v=poly[i+1]
            nxt.append((a*b,u*b+v*a))
        if len(poly)%2:
            nxt.append(poly[-1])
        poly=nxt
    R,rem=divmod(poly[0][1],fmpz_poly([fmpz(factorial(N))]))
    assert rem.is_zero() and R.degree()<=bound
    for j in (-7057,7058):
        assert U[-1](j) and V[-1](j)
        assert R(j)==ev(j)[1]
    assert R.degree()==13932 and R.height_bits()==39493
    print('14113 exact signed samples, s=0 omitted, two external exact matches')
    print('degree bound 14112, actual signed characteristic-zero resultant degree 13932')
    return R//R.content()

def actual_high_early(u,p0,s0,prime):
    K=fq_default_ctx(prime,degree=1)
    p,s=K(p0),K(s0)
    data=u.high_at(K,p,s)
    assert not isinstance(data[0],str)
    P,X,G,M=data
    N=(X-p)*(X-s)*M
    e=K(1);zero=K(0)
    h=X*(X-1)*(X-p)*(X-s)
    def I(f):
        return P([zero]+[a/(i+1)for i,a in enumerate(f.coeffs())])
    i,j=I(h),I(X*h)
    U0=s*G(s)*i(p)-p*G(p)*i(s)
    U1=s*G(s)*j(p)-p*G(p)*j(s)
    A=lambda q:U0*(s*G(s)*j(q)-q*G(q)*j(s))-U1*(s*G(s)*i(q)-q*G(q)*i(s))
    roots=M.roots()
    assert len(roots)==4 and all(m==1 and not G(x).is_zero()for x,m in roots)
    rem=[x for x,m in roots]
    survivors=[]
    for q,x in permutations(rem,2):
        r=1-q
        ell=1-x
        J=lambda z:z**5/5-r*z**4/2+r*r*z**3/3
        Z=30*J(ell)
        high=A(q)*N(1)*(-G(q)*Z+G(x)*r**5)+A(e)*q*r*G(q)*N.derivative()(q)*Z
        if not high.is_zero():continue
        tmp=[]
        for y in rem:
            if y==q or y==x:continue
            t=1-y
            F=G(ell)*(J(t)-t*t*(t-r)**2*(t-ell))-G(t)*J(ell)
            tmp.append((int(t),int(F)))
        assert len(tmp)==2
        survivors.append((int(q),int(x),int(r),int(ell),tuple(sorted(tmp))))
    return sorted(map(int,rem)),survivors

def verify_projected(R,A,B,u):
    assert R.degree()==13932 and R.height_bits()==37899 and R.content()==1
    s=fmpz_poly([0,1])
    G=fmpz_poly([-1,20,-120,300,-330,132])
    Q5=fmpz_poly([-1,40,-360,1200,-1650,792])
    pre=s**432*G**1080*Q5**108
    J,r=divmod(R,pre)
    assert r.is_zero() and J.degree()==7560
    J=J//J.content()
    assert R==J*pre or R==-J*pre
    assert J.height_bits()==26002
    u.irred(Q5,(19,))
    u.irred(J,(13,17,19,23,29,31,37))
    assert J.gcd(s*G*Q5).degree()==0
    print('exact factor product: s^432·(132G)^1080·Q5^108·J7560')
    print('independent finite-prime degree profiles prove both eligible factors irreducible')
    u.root_guard(Q5,13,12)
    J5=fmpq_poly(Q5.coeffs())
    a,ea=u.saturated(A,J5);b,eb=u.saturated(B,J5)
    assert ea==(0,0,12) and eb==(0,0,9)
    assert (len(a)-1,len(b)-1)==(156,27)
    def red13(v):
        w=[x(fmpq(12))for x in v]
        return nmod_poly([int(a.numerator%13)*pow(int(a.denominator%13),-1,13)%13
                          for a in w],13)
    x,y=red13(a),red13(b)
    assert x.degree()==156 or y.degree()==27
    assert x.gcd(y).degree()==0
    print('Q5: exact p=s saturation powers 12 and 9; no common p at (13,s=12)')

    p0,s0,prime=3,16,19
    u.root_guard(J,prime,s0)
    x,y=[u.at(f,s0,prime)for f in (A,B)]
    assert (x.degree(),y.degree())==(168,36)
    assert x.gcd(y)==nmod_poly([-p0,1],prime)
    rem,survivors=actual_high_early(u,p0,s0,prime)
    assert rem==[4,7,13,17]
    assert survivors==[(17,7,3,13,((7,14),(16,10)))]
    print('J7560: prime 19, s=16 and p=3, four roots [4,7,13,17]')
    print('one original late (q,x,r,l)=(17,7,3,13); original early F residues 14 and 10')
    print('PASS: no real actual order 12 in the distinct movable fourth truthful-site chart')

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--workers',type=int,default=4,help='use 0 for sequential replay')
    a=parser.parse_args()
    assert 0<=a.workers<=8
    W,C,u=source()
    verify_projected(interpolate(W,C,a.workers),W,C,u)
