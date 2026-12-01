"""Necessary exact third-defect test at the next physical arm."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'dirk14-seven-old-asymmetric-regular-support-survivors'))
from last_arm import run,trim_guard
import sympy as S
from sympy.polys.rings import ring
from functools import reduce
from itertools import permutations


def calc():
    data,nr,aa=run()
    D,Q5,P,th,n,den,C,H,K0,K1=data
    K=S.QQ.algebraic_field(S.CRootOf(nr,0))
    F,U=ring("U",K)
    a=K.zero
    for c in aa.all_coeffs():a=a*K.unit+K.convert(c)
    r=K.unit
    shape=[D,*Q5,*P,*th,*n,den,K0,K1]
    dif=max([max(v.degrees()[:2])for v in shape if v])
    ap=[K.one];rp=[K.one]
    for i in range(dif):
        ap.append(ap[-1]*a)
        rp.append(rp[-1]*r)
    def get(f):
        a={}
        for (i,j,k),b in f.terms():
            a[k]=a.get(k,K.zero)+ap[i]*rp[j]*K.from_sympy(S.Rational(str(b)))
        assert not any(v for i,v in a.items()if i>1),f.degrees()
        return a.get(0,K.zero),a.get(1,K.zero)
    d,p=get(D)
    assert d and not p
    c0,c0p=get(n[0])
    c1,c1p=get(n[3])
    assert c0 and c1 and not c0p and not c1p
    du,dv=get(den)
    k0,k1=get(K0)
    w0,w1=get(P[0])
    p00,p01=get(K1)
    assert c0*p00==c1*k0 and c0*p01==c1*k1
    assert all(not any(get(n[i]))for i in (1,4))
    def coeffs(ls,n):
        return [F.from_dict({(i,):get(c)[j]for i,c in enumerate(ls)})for j in range(n)]
    Q0,Q1=coeffs(Q5,2)
    assert Q0.degree()==5 and Q1 and Q0.gcd(Q1)==F.one
    h0,h1=coeffs(th,2)
    f0=-Q0
    f1=Q1
    Dd=du*f1+dv*f0
    Kk=k0*f1+k1*f0
    Pw=w0*f1+w1*f0
    Hh=h0*f1+h1*f0
    pol=(3*U+2)*Kk*Dd*d-(U+1)**2*(U-2)*Hh*Pw*c0
    g=f1*Dd*Pw*Hh*U*(U*U-1)*(U*U-a)*(U-r)*(3*U+2)
    pol=trim_guard(pol,g)
    assert pol.degree()==5 and pol.gcd(g)==F.one
    print("Exact last-arm quotient degree",pol.degree(),flush=True)
    def aspoly(f):
        return f if hasattr(f,"ring")else F.ground_new(f)
    def z(f):return aspoly(f)%pol
    def inv(f):
        f=aspoly(f)
        x,y,g=f.gcdex(pol)
        if g!=F.one:
            print("DENOMINATOR BRANCH gcd degree",g.degree(),flush=True)
            raise AssertionError("not a unit: branch must be preserved")
        assert x*f+y*pol==F.one
        return z(x)
    t0=z(f0*inv(f1))
    if any(c0*get(n[5])[i]-c1*get(n[2])[i] for i in range(2)):
        d3p=z(c0*(get(n[5])[0]+get(n[5])[1]*t0)-
               c1*(get(n[2])[0]+get(n[2])[1]*t0))
    else:d3p=F.zero
    ddg=d3p.gcd(pol)
    print("Exact D3 supported constant/quadratic coefficient rank-drop gcd degree",ddg.degree(),flush=True)
    assert ddg==F.one
    lam=z((k0+k1*t0)*(du+dv*t0)*inv(8*c0*(w0+w1*t0)))
    th0=[z((a+b*t0)/d) for a,b in map(get,th)]
    e=U
    def factor(n):return F.ground_new(K.from_sympy(S.Rational(n)))
    x=z((1+e)/2)
    first=z((11*lam)/8)
    def ev(f,e):
        m=F.zero
        for c in f[::-1]:m=z(m*e+c)
        return m
    last=z(x**2*(x*x/4-x/4-factor('1/8'))*ev(th0,e)+(1-x)*(factor('3/2')+x)*lam)
    gs=z((last-first)*inv(e))
    q=[z((a+b*t0)/d)for a,b in map(get,Q5)]
    top=[F.zero]*5
    for i in range(4,-1,-1):top[i]=z(q[i+1]+(e*top[i+1]if i<4 else F.zero))
    assert not z(q[0]+e*top[0]) and top[-1]==F.one
    def mul(p,q):
        w=[F.zero]*(len(p)+len(q)-1)
        for i,a in enumerate(p):
            for j,b in enumerate(q):w[i+j]=z(w[i+j]+a*b)
        return w
    def sc(p,c):return [z(v*c) for v in p]
    def add(p,q):
        return [z((p[i]if i<len(p)else F.zero)+(q[i]if i<len(q)else F.zero))
                for i in range(max(len(p),len(q)))]
    def prod(*ls):return reduce(mul,ls,[F.one])
    s=factor('1/2')
    v=[s,s]
    ph1=sc(add([F.one],sc(v,-1)),z((1-x)*(1-s)))
    Iph=add(add(sc(prod(v,v,v,v),factor('-1/12')),
                sc(prod(v,v,v),(x+s)/6)),sc(prod(v,v),-x*s/2))
    H1=add([first,gs],sc(add(sc(add(v,[x+s]),factor('5/6')),sc(ph1,2)),-lam))
    ff=add(H1,mul(th0,Iph))
    def rem(G,m):
        a=G[:]
        while len(a)>=len(m):
            k=len(a)-len(m)
            c=a.pop()
            for i,v in enumerate(m[:-1]):a[k+i]=z(a[k+i]-c*v)
        return a+[F.zero]*(len(m)-1-len(a))
    MM=[rem([F.zero]*i+ff,top)for i in range(4)]
    def det(M):
        return z(sum(((-1)**sum(p[i]>p[j]for i in range(4)for j in range(i+1,4))*
                       reduce(lambda a,b:z(a*b),[row[i]for i,row in zip(p,M)],F.one)
                       for p in permutations(range(4))),F.zero))
    no=det(MM)
    pf=pol.gcd(no)
    assert pf==F.one
    print("Penultimate physical cubic multiplication-resultant gcd degree 0.")
    print("No guarded regular survivor passes the true order-twelve D3 test.")
    return K,pol,pf,top,ff,d3p

if __name__=="__main__":calc()
