"""All residue factors of the exact 12732-degree regular shared-final quotient."""
from math import prod
from itertools import permutations
from flint import nmod_poly,fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx
from original_places import u,contact
from hashlib import sha256
from pathlib import Path
HERE=Path(__file__).resolve().parent
import sympy as S

def coeff(F):
 D=F.to_dict();m,n=F.degrees()
 return [[D.get((i,j),0)for j in range(n+1)]for i in range(m+1)]

def norms(K,P,X,M,qpairs,fpairs):
    Z=P(0);O=P(1)
    def mul(a,b):return a.mul_mod(b,M)
    C=[Z]*4;d=Z
    for i in range(4,-1,-1):
        if i<4:C[i]=d
        d=mul(X,d)+P([M[i]])
    assert d.is_zero() and C[3]==O
    O3=(O,Z,Z); Q3=(Z,O,Z)
    def add(a,b):return tuple(u+v for u,v in zip(a,b))
    def m3(a,b):
        q=[Z]*5
        for i,x in enumerate(a):
            if x.is_zero():continue
            for j,y in enumerate(b):
                if not y.is_zero():q[i+j]+=mul(x,y)
        for i in (4,3):
            if q[i].is_zero():continue
            for j in range(3):q[i-3+j]-=mul(q[i],C[j])
        return tuple(q[:3])
    k=max(f.degree()for f,g in qpairs+fpairs)
    pw=[O3]
    for i in range(k):pw.append(m3(pw[-1],Q3))
    def value(pairs):
        out=(Z,Z,Z)
        for fp,gp in pairs:
            a=(Z,Z,Z)
            for i,c in enumerate(fp.coeffs()):
                a=add(a,tuple(z*c for z in pw[i]))
            b=gp%M
            out=add(out,tuple(mul(x,b)for x in a))
        a,b,c=(m3(out,h)for h in pw[:3])
        return (mul(a[0],mul(b[1],c[2])-mul(b[2],c[1]))
              - mul(a[1],mul(b[0],c[2])-mul(b[2],c[0]))
              + mul(a[2],mul(b[0],c[1])-mul(b[1],c[0])))
    return value(qpairs),value(fpairs)

def actual_quad(K,p,s,geo):
 P,X,G,M=geo
 if M.gcd(G).degree():return 'dead M root',
 N=(X-p)*(X-s)*M
 g=G(1);r=1-s;z=K(0);e=K(1)
 def I(h):return P([z]+[c/(i+1)for i,c in enumerate(h.coeffs())])
 h=X*(X-1)*(X-p)*(X-s)
 j0,j1=I(h),I(h*X)
 R=[j0,j1]
 a=[s*G(s)*I0(p)-p*G(p)*I0(s)for I0 in R]
 b=[g*I0(p)-p*G(p)*I0(1)for I0 in R]
 aq=[s*G(s)*I0-X*G*I0(s)for I0 in R]
 bq=[g*I0-X*G*I0(1)for I0 in R]
 D=g*g*(a[0]*aq[1]-a[1]*aq[0])
 F=(s*G(s))**2*(b[0]*bq[1]-b[1]*bq[0])
 H=(1-X)**5/5-r*(1-X)**4/2+r*r*(1-X)**3/3
 Z=30*H
 E=N(1)*(-G(s)*Z+G*r**5)
 J=g*r*N.derivative()(s)*Z
 S=(1-X)**2*(1-X-r)**2
 assert G.compose(1-X)==-G
 qpairs=[(D,E),(F,J)]
 fpairs=[(-H-X*S,G),(S,X*G),(G,H)]
 Qa,Pa=norms(K,P,X,M,qpairs,fpairs)
 M0=M.gcd(Qa).gcd(Pa)
 if M0.degree()==0:
    return 0,0,0,0,0
 xx=M0.roots()
 if len(xx)!=M0.degree() or any(m!=1 for x,m in xx):
    return 'large first field',M0.degree()
 checked=0; at_infinity=0; transfer=0; ordered=0
 for x,m in xx:
    rem,rr=divmod(M,X-x);assert rr.is_zero()
    n,d0=E(x),J(x)
    q0=rem.gcd(D*n+F*d0)
    t0=rem.gcd(-(H+X*S)*G(x)+S*(x*G(x))+G*H(x))
    assert q0.degree()>0 and t0.degree()>0
    pairs=q0.degree()*t0.degree()-q0.gcd(t0).degree()
    if pairs==0:continue
    ordered+=pairs
    if n.is_zero() and d0.is_zero():
       if q0.degree()!=1:return 'unresolved degenerate lambda',q0.degree()
       q=-q0[0]
       n,d0=-F(q),D(q)
       transfer+=1
       if n.is_zero() and d0.is_zero():return 'lambda row',
    checked+=1
    at_infinity+=int(d0.is_zero())
    for sigma in (s,p):
       Q=[]
       for i in range(3):
          a=I(X*(X-1)*(X-sigma)*X**i)
          u=a(p)/(p*G(p))-a(s)/(s*G(s))
          w=a(1)/g-a(s)/(s*G(s))
          Q.append((n+d0)*u-d0*w)
       err=contact(K,P,Q,sigma)
       if err:return err,M0.degree(),checked
 if checked:
    rr=M.roots()
    assert len(rr)==4 and all(m==1 for a,m in rr)
    xs=[a for a,m in rr]
    brute=[]
    for q,x,t in permutations(xs,3):
        if not (D(q)*E(x)+F(q)*J(x)).is_zero():continue
        if not (-(H(t)+t*S(t))*G(x)+S(t)*x*G(x)+G(t)*H(x)).is_zero():continue
        brute.append((q,x,t))
    assert len(brute)==ordered
 return M0.degree(),checked,at_infinity,transfer,ordered

def atom(h,k,AA,BB):
 co=[int(v)for v in h.coeffs()]
 K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(k)(co),var='s')
 s=K.gen();P=fq_default_poly_ctx(K)
 ev=lambda c:K([int(v%k)for v in c])
 a,b=[P([ev(f)for f in aa])for aa in (AA,BB)]
 if a.degree()!=108 and b.degree()!=48:return 'p infinity',
 g=a.gcd(b)
 if g.degree()==0:return ('empty p',0)
 roots=g.roots()
 if sum(m for p,m in roots)!=g.degree():return 'large p relative',g.degree()
 census=[]
 for p,m in roots:
    data=u.high_at(K,p,s)
    if isinstance(data[0],str):return data
    c=actual_quad(K,p,s,data)
    if isinstance(c[0],str):return c
    census.append((m,*c))
 return (a.degree(),b.degree(),g.degree(),tuple(census))


def field_factor(f,k):
    d=f.degree()
    assert f.leading_coefficient()==1
    # Independent exact Rabin test for every reported residue factor.
    T=nmod_poly([0,1],k)%f
    targets={d//int(q)for q in S.factorint(d)}
    a=T
    for i in range(1,d+1):
        a=a.pow_mod(k,f)
        if i in targets:
            assert (a-T).gcd(f).degree()==0
    assert a==T

def residue_bytes(Q):
    k=59
    assert Q.degree()==12732 and Q.content()==1
    a=nmod_poly([int(v%k)for v in Q.coeffs()],k)
    assert a.degree()==Q.degree()
    a *= pow(int(a.leading_coefficient()),-1,k)
    return bytes(int(v)for v in a.coeffs())

def fixture():
    r=(HERE/'residue_q59.bin').read_bytes()
    assert len(r)==12733 and max(r)<59 and r[-1]==1
    return nmod_poly(list(r),59)

def verify_high(Q,A,B):
    r=residue_bytes(Q)
    assert r==(HERE/'residue_q59.bin').read_bytes()
    return verify_residue(fixture(),A,B)

def verify_residue(a,A,B):
    prime=59
    assert bool(S.isprime(prime)) and a.degree()==12732 and a.leading_coefficient()==1
    c,fs=a.factor()
    assert a==c*prod((h**m for h,m in fs),start=nmod_poly([1],prime))
    degrees=[1,2,2,2,2,2,2,4,4,5,5,6,7,14,16,18,20,22,24,32,32,39,43,46,
             47,60,64,95,98,100,117,123,151,152,155,160,163,191,195,202,
             228,248,265,287,288,296,311,429,438,605,613,627,711,713,789,
             858,1241,1362]
    fs=sorted(fs,key=lambda t:(t[0].degree(),tuple(map(int,t[0].coeffs()))))
    assert [h.degree()for h,m in fs]==degrees
    assert len(fs)==58 and all(m==1 for h,m in fs) and sum(degrees)==12732
    hsh=sha256()
    aa,bb=map(coeff,(A,B))
    total=[0,0,0,0,0]; expanded_checks=0
    for h,m in fs:
        field_factor(h,prime)
        r=atom(h,prime,aa,bb)
        dA,dB,ng,rows=r
        assert (dA,dB)==(108,48)
        assert ng==1 and len(rows)==1 and rows[0][0]==1
        for j,k in enumerate(rows[0][1:]):total[j]+=k
        hsh.update((','.join(map(str,h.coeffs()))+'\n').encode())
        print('residue',h.degree(),m,'p degrees',dA,dB,
              'first/contact/λ-infinity/fallback/ordered',rows[0][1:])
        expanded_checks+=h.degree()*rows[0][-1]
    assert total==[18,8,0,0,8] and expanded_checks==1800
    print('all 58 distinct residue factors:',hsh.hexdigest())
    print('first/contact/λ-infinity/fallback/ordered counts:',*total)
    print('ordered (q,x,t) after residue conjugacy:',expanded_checks,
          '; two physical head contacts per ordered triple')
    print('PASS: all original shared-final scalar labels excluded, both W_s and W_p')
    return total,hsh.hexdigest()
