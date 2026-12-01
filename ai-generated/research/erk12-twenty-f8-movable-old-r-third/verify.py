"""Close the real movable-old r-third chart from actual last masks and early ingress."""
from itertools import permutations
from math import comb,factorial,lcm,prod
from flint import (
    fmpz, fmpq, fmpz_poly, fmpq_poly, fmpz_mpoly_ctx, nmod_poly,
    fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx,
)
import sympy as S

p,s,t,X=S.symbols("p s t X")
QQ=S.Rational
G=lambda x:x**5-5*x**4/2+QQ(25,11)*x**3-QQ(10,11)*x*x+QQ(5,33)*x-QQ(1,132)
G4=lambda x:x**4-2*x**3+QQ(4,3)*x*x-x/3+QQ(1,42)
P=X*(X-1)*(X-s)
L=p*G(p); R=s*G(s)
def I(q):
    return S.Poly(q,X).integrate().as_expr()
def Q(h):
    i=I(h)
    return S.expand(R*i.subs(X,p)-L*i.subs(X,s))
def HH(h):
    i=I(h)
    return S.expand(R*i.subs(X,t)-t*G(t)*i.subs(X,s))
ctx=fmpz_mpoly_ctx.get(('t','p','s'))
def fm(a):
    f=S.Poly(a,t,p,s,domain=S.QQ).clear_denoms()[1].primitive()[1]
    return ctx.from_dict({idx:int(c)for idx,c in f.terms()})
def out(a):
    return sum(int(c)*t**i*p**j*s**k for (i,j,k),c in a.to_dict().items())

ctx2=fmpz_mpoly_ctx.get(('p','s'))
def bivar(f):
    assert all(i==0 for i,j,k in f.to_dict())
    return ctx2.from_dict({(j,k):c for (i,j,k),c in f.to_dict().items()})

def equations():
    q=[Q(P*X**i) for i in range(3)]
    # Exact growing-bank input is the true p/s difference, not a nominal polynomial.
    assert all(S.cancel(v/(p*s*(p-s))).is_polynomial(p,s) for v in q)
    q=[S.cancel(v/(p*s*(p-s))) for v in q]
    q0,q1,q2=q
    N=12*t*t-45*t+40
    D=15*(t-2)**2
    K=3*t*t*N*N-15*t*N*D+20*D*D
    C=t*D*q2-(t*N+2*D)*q1+2*N*q0
    J=S.cancel((120*t*(t-2)*(q1*D-q0*N)*(N-D)*(N-s*D)+N*N*K*(q1*t-2*q0)*(2-s*t))/(t*N-2*D))
    assert S.Poly(J,t).degree()==9
    assert fm(C).degrees()==(3,4,5) and fm(J).degrees()==(9,4,6)
    cs=fm(C).resultant(fm(J),'t')
    u,ff=cs.factor()
    assert cs==u*prod(a**m for a,m in ff)
    assert [(r.degrees(),m)for r,m in ff]==[((0,4,5),1),((0,8,10),1),((0,36,48),1)]
    contact=[bivar(r) for r,m in ff]

    d=S.cancel((G4(p)*G(s)-G4(s)*G(p))/(s-p))
    N=d*(X-p)*G(X)+G(s)*(G(p)*G4(X)-G4(p)*G(X))
    M=S.cancel(N.subs(X,t)/((t-p)*(t-s)))
    h=P*(X-p)
    a=S.expand(Q(h)*HH(X*h)-Q(X*h)*HH(h))
    a=S.cancel(a/(p*s*s*t*(p-s)*(t-p)*(t-s)))
    assert a.is_polynomial(t,p,s)
    assert fm(M).degrees()==(4,4,4) and fm(a).degrees()==(3,5,10)
    ds=fm(M).resultant(fm(a),'t')
    u,ff=ds.factor()
    assert ds==u*prod(a**m for a,m in ff)
    weights=prod(r for r,m in ff if m==4)
    assert fm(G(s))*weights.leading_coefficient()==weights*fm(G(s)).leading_coefficient()
    assert [(r.degrees(),m)for r,m in ff]==[((0,32,32),1),((0,0,1),4),((0,0,4),4)]
    return bivar(ff[0][0]),contact
def interpolate_result(a,b):
    def coeff(f):
        q=f.to_dict();m,d=f.degrees()
        return [fmpz_poly([q.get((j,k),0)for k in range(d+1)])for j in range(m+1)]
    af,bf=coeff(a),coeff(b)
    na,nb=len(af)-1,len(bf)-1
    D=na*b.degrees()[1]+nb*a.degrees()[1]
    offset=3
    while any(not af[-1](x) or not bf[-1](x)for x in range(offset,offset+D+1)):
        offset+=D+1
    vals=[]
    for j in range(D+1):
        x=offset+j
        A=fmpz_poly([f(x)for f in af]); B=fmpz_poly([f(x)for f in bf])
        assert A.degree()==na and B.degree()==nb
        y=A.resultant(B) * fmpz(comb(D,j))
        vals.append((fmpz_poly([-x,1]), y if (D-j)%2==0 else -y))
    vals=[(w,fmpz_poly([y]))for w,y in vals]
    while len(vals)>1:
      ls=[]
      for j in range(0,len(vals)-1,2):
          a,u=vals[j];b,v=vals[j+1]
          ls.append((a*b,u*b+v*a))
      if len(vals)%2:ls.append(vals[-1])
      vals=ls
    y,r=divmod(vals[0][1],fmpz_poly([fmpz(factorial(D))]))
    assert not r and y.degree()<=D
    for x in (offset-2,offset-1,offset+D+1):
      A=fmpz_poly([f(x)for f in af]); B=fmpz_poly([f(x)for f in bf])
      if A.degree()==na and B.degree()==nb:assert y(x)==A.resultant(B)
    return y,D

def at(a,s,p):
    b=[0]*(1+a.degrees()[0])
    for (i,j),v in a.to_dict().items():b[i]=(b[i]+int(v%p)*pow(s,j,p))%p
    return nmod_poly(b,p)
def high_at(K,p,s):
    P=fq_default_poly_ctx(K); X=P.gen(); c=K(1); z=K(0)
    G=X**5-(c*5/2)*X**4+(c*25/11)*X**3-(c*10/11)*X*X+(c*5/33)*X-c/132
    H=X**4-2*X**3+(c*4/3)*X*X-(c/3)*X+c/42
    if any(n.is_zero() or n==1 or G(n).is_zero() for n in (p,s)) or p==s:
        return "clock",
    dn=H(p)*G(s)-H(s)*G(p)
    if dn.is_zero():return "d",
    ep=(s-p)*G(p)*G(s)/dn
    h=p+(s-p)*G(s)*H(p)/dn
    N=(X-h)*G+ep*H
    if N(0).is_zero() or N(1).is_zero():return "endpoint",
    if N.gcd(N.derivative()).degree()!=0:return "disc",
    M,rr=divmod(N,(X-p)*(X-s))
    assert rr.is_zero() and M.degree()==4 and M[4]==1
    return P,X,G,M
def shape(K,p,s,o):
    P,X,G,M=o
    z=K(0);c=K(1)
    ro=M.roots()
    assert len(ro)==4 and all(m==1 for n,m in ro)
    rs=[n for n,m in ro]
    u=s*G(s);v=p*G(p)
    def I(p):return P([z]+[v/(i+1)for i,v in enumerate(p.coeffs())])
    hh=X*(X-1)*(X-p)*(X-s)
    j0=I(hh);j1=I(X*hh)
    P0=u*j0(p)-v*j0(s);P1=u*j1(p)-v*j1(s)
    det=[]
    for q in rs:
        assert not G(q).is_zero()
        Q0=u*j0(q)-q*G(q)*j0(s);Q1=u*j1(q)-q*G(q)*j1(s)
        if not (P0*Q1-P1*Q0).is_zero():continue
        det.append(q)
    n=0
    for q in det:
        rr=[1-x for x in rs if x!=q]
        for l,t,r in permutations(rr):
            if l.is_zero() or l==1 or t.is_zero() or t==1 or r.is_zero() or r==1:
               return "stage clock",len(det)
            I0=lambda a:a**5/5-r*a**4/2+r*r*a**3/3
            S0=t*t*(t-r)**2
            F=G(l)*(I0(t)-S0*(t-l))-G(t)*I0(l)
            if F.is_zero():n+=1
    return len(det),n
def place(a,b,k,s,maxext=200):
    return at_place(at(a,s,k),at(b,s,k),a.degrees()[0],b.degrees()[0],k,s,maxext)
def at_place(rg,rt,da,db,k,s,maxext=200):
    # With at least one unit leading coefficient, genuine p is integral.
    assert rg.degree()==da or rt.degree()==db
    g=rg.gcd(rt)
    if g.degree()==0:return "no common p",
    passed=[]
    mu,atoms=g.factor()
    assert g==prod((f**m for f,m in atoms),start=nmod_poly([int(mu)],k))
    for f,m in atoms:
        d=f.degree();co=[int(v)for v in f.coeffs()]
        K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(k)(co),var='u')
        p=K.gen()
        v=high_at(K,p,K(s))
        assert not isinstance(v[0],str),v
        e=lcm(*(h.degree()for h,m in v[3].factor()[1]))
        assert d*e<=maxext
        if e>1:
            K=fq_default_ctx(k,degree=d*e,var='v')
            roots=fq_default_poly_ctx(K)(co).roots()
            assert len(roots)==d
            p=roots[0][0];v=high_at(K,p,K(s))
            assert not isinstance(v[0],str)
        ans,n=shape(K,p,K(s),v)
        assert not isinstance(ans,str) and n==0
        passed.append((d,e,ans,n))
    return tuple(passed),g.degree()
def saturated(a,J):
    P,QQ=fmpq_poly,fmpq
    z=a.to_dict();np,ns=a.degrees()
    v=[P([QQ(z.get((i,j),0))for j in range(ns+1)])%J for i in range(np+1)]
    def trim(w):
        while w and not w[-1]:w.pop()
        return w
    trim(v)
    removed=[]
    for x in (P([0]),P([1]),P([0,1])%J):
        m=0
        while len(v)>1:
            w=[P()for _ in range(len(v)-1)]
            s=v[-1]
            for i in range(len(w)-1,-1,-1):w[i],s=s,(v[i]+x*s)%J
            if s:break
            v=trim(w);m+=1
        removed.append(m)
    return v,tuple(removed)


def resultant(a,b):
    c=a.resultant(b,'p')
    co=c.to_dict()
    assert all(i==0 for i,j in co)
    return fmpz_poly([co.get((0,j),0) for j in range(c.degrees()[1]+1)])

def factors(f):
    content,blocks=f.factor_squarefree()
    ans=[]
    for b,m in blocks:
        c,irreducibles=b.factor()
        assert b==c*prod(g**n for g,n in irreducibles)
        ans.extend((g,m*n) for g,n in irreducibles)
        content*=c**m
    assert f==content*prod(g**n for g,n in ans)
    return ans

def red(a,p):
    return nmod_poly([int(v%p)for v in a.coeffs()],p)

def irred(a,places):
    d=a.degree()
    assert a.content()==1
    poss=(1<<d)-2
    for p in places:
        assert bool(S.isprime(p))
        f=red(a,p)
        assert f.degree()==d
        c,fs=f.factor()
        assert f==prod((r**m for r,m in fs),start=nmod_poly([int(c)],p))
        qs=1
        for g,m in fs:
            for _ in range(m):qs |= qs << g.degree()
        poss&=qs
    assert poss==0

def root_guard(a,p,x):
    assert bool(S.isprime(p))
    R=red(a,p)
    assert R.degree()==a.degree() and R(x)==0 and R.derivative()(x)!=0

def main():
    print('literal pure contact and actual third-last late mask')
    L,C=equations()
    # Projection in X=p. Interpolation is an independent exact implementation
    # of the largest determinant, with a degree bound from the Sylvester matrix.
    outs=[resultant(L,A)for A in C[:2]]
    pol,deg=interpolate_result(L,C[2])
    assert deg==2688
    outs.append(pol)
    assert [f.degree()for f in outs]==[280,568,2628]
    assert [f.height_bits()for f in outs]==[754,1600,6986]
    gw=S.Poly(s*G(s),s).clear_denoms()[1].primitive()[1]
    guard=fmpz_poly([int(x)for x in reversed(gw.all_coeffs())])
    exact_factors=(
      ((124,1),(5,4),(1,16),(1,24),(4,24)),
      ((272,1),(5,8),(1,16),(1,48),(4,48)),
      ((1224,1),(5,36),(1,144),(1,216),(4,216)),
    )
    regs=((31,10),(47,41),(29,6))
    irrs=((13,41),(13,19,29,37,67),(13,29,47))
    small_irrs=(19,)
    allsmall=[]
    for i,(A,r) in enumerate(zip(C,outs)):
        fs=factors(r)
        assert sorted((g.degree(),m)for g,m in fs)==sorted(exact_factors[i])
        eligible=[g for g,m in fs if guard%g!=0]
        assert sorted(g.degree()for g in eligible)==[5,exact_factors[i][0][0]]
        J=next(g for g in eligible if g.degree()>5)
        irred(J,irrs[i])
        prime,x=regs[i]
        root_guard(J,prime,x)
        out,dp=place(L,A,prime,x)
        assert out==((1,2,1,0),) and dp==1
        print('exact projection',i,r.degree(),'large label',J.degree(),'place',(prime,x),
              'p degree/split/q survivors/early survivors',out)
        J=next(g for g in eligible if g.degree()==5)
        allsmall.append(J)
        assert J==fmpz_poly([-1,40,-360,1200,-1650,792])
        irred(J,small_irrs)
        prime,x=13,12
        root_guard(J,prime,x)
        j=fmpq_poly(J.coeffs())
        a,ea=saturated(L,j);b,eb=saturated(A,j)
        assert ea==(0,0,4) and eb==(0,0,(1,2,9)[i])
        assert (len(a)-1,len(b)-1)==(28,(3,6,27)[i])
        xx=fmpq(x)
        to_nmod=lambda v:nmod_poly(
            [int(h(xx).numerator%prime)*pow(int(h(xx).denominator%prime),-1,prime)%prime
             for h in v],prime)
        assert at_place(to_nmod(a),to_nmod(b),len(a)-1,len(b)-1,prime,x)==('no common p',)
        print('label 5 exact p=s factors',ea[-1],eb[-1],'place',(prime,x),'no common p')
    assert all(a==allsmall[0] for a in allsmall)
    print('PASS: every guarded real movable-old third-interior chronology fails ordinary 12')

if __name__=='__main__':
    main()
