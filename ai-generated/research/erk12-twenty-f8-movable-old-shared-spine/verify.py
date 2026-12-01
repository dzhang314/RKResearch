"""Guarded common distinct-root scalar spine for both final truthful old sites."""
from importlib.util import module_from_spec,spec_from_file_location
from pathlib import Path
from itertools import combinations
from math import prod
import runpy
from flint import fmpz_poly,fmpz_mpoly_ctx,fq_default_ctx
import sympy as S
HERE=Path(__file__).resolve().parent
spec=spec_from_file_location('pure',HERE.parent/'erk12-twenty-f8-movable-old-r-third'/'verify.py')
u=module_from_spec(spec)
spec.loader.exec_module(u)

def scalar_inputs():
    p,s,x,X=u.p,u.s,u.t,u.X
    c=S.symbols('c')
    G,H,I=u.G,u.G4,u.I
    g=G(S.Integer(1))
    d=S.cancel((H(p)*G(s)-H(s)*G(p))/(s-p))
    N=d*(X-p)*G(X)+G(s)*(G(p)*H(X)-H(p)*G(X))
    M=S.cancel(N.subs(X,x)/((x-p)*(x-s)))
    Y=fmpz_mpoly_ctx.get(('x','c','p','s'))
    C=fmpz_mpoly_ctx.get(('c','p','s'))
    Z=u.ctx2
    def primitive(f):
        T=S.Poly(f,x,c,p,s,domain=S.QQ).clear_denoms()[1].primitive()[1]
        return Y.from_dict({idx:int(a)for idx,a in T.terms()})
    mp=primitive(M)
    def keep(f,profile):
        R=mp.resultant(primitive(f),'x')
        ct,fs=R.factor()
        assert R==ct*prod(g**m for g,m in fs)
        guards=[primitive(x)for x in (p,s,p-1,s-1,p-s,G(p),G(s),d,
                 N.subs(X,0),N.subs(X,1),S.diff(N,X).subs(X,p),S.diff(N,X).subs(X,s))]
        (a,m),=[(g,m)for g,m in fs if all(h%g for h in guards)]
        assert a.degrees()==(0,)+profile and m==1
        assert all(i==0 for i,b,j,k in a.to_dict())
        return C.from_dict({(b,j,k):v for (i,b,j,k),v in a.to_dict().items()})
    h=X*(X-1)*(X-p)*(X-s)
    V=[I(h),I(X*h)]
    v=lambda y,z:[z*f.subs(X,y)-y*G(y)*f.subs(X,s)for f in V]
    e=lambda y:[g*f.subs(X,y)-y*G(y)*f.subs(X,1)for f in V]
    det=lambda u,v:u[0]*v[1]-u[1]*v[0]
    a=S.cancel(g*g*det(v(p,s*G(s)),v(x,s*G(s)))/(p*x*(x-p)*s*G(s)))
    b=S.cancel(s*G(s)*det(e(p),e(x))/(p*x*(x-p)))
    assert a.is_polynomial(x,p,s) and b.is_polynomial(x,p,s)
    r=1-s;ell=1-x
    Z0=ell**3*(6*ell*ell-15*r*ell+10*r*r)
    alpha=g*r*S.diff(N,X).subs(X,s)*Z0
    beta=-N.subs(X,1)*(-G(s)*Z0+G(x)*r**5)
    late=keep(a*c+b,(4,40,44))
    old=keep(alpha*c+beta,(4,32,52))
    diag=keep(a*beta-b*alpha,(0,44,68))
    guards=[(name,u.bivar(u.fm(pol)))for name,pol in [
        ('N1',N.subs(X,1)),('Nprime_s',S.diff(N,X).subs(X,s)),
        ('s-1',s-1),('G(s)',G(s)),('p-1',p-1),('p-s',p-s),('G(p)',G(p))
    ]]
    return late,old,diag,guards

def coefficient(a):
    q=a.to_dict()
    return [u.ctx2.from_dict({(i,j):v for (k,i,j),v in q.items()if k==r})
            for r in range(5)]

def bezout(al,be):
    A,B=coefficient(al),coefficient(be)
    zero=u.ctx2.constant(0)
    H=[[zero for _ in range(4)]for _ in range(4)]
    for i in range(1,5):
        for j in range(i):
            z=A[i]*B[j]-A[j]*B[i]
            for k in range(i-j):
                H[i-1-k][j+k]+=z
    assert all(H[i][j]==H[j][i] for i in range(4)for j in range(4))
    def m(cols,i,j):
        a,b=cols
        return H[i][a]*H[j][b]-H[j][a]*H[i][b]
    R=zero
    for v in combinations(range(4),2):
        out=[i for i in range(4)if i not in v]
        R+=(-1)**(1+sum(v))*m(v,0,1)*m(out,2,3)

    def specialize(poly,p,s):
        return sum(v*p**i*s**j for (i,j),v in poly.to_dict().items())
    for p,s in ((2,3),(3,4)):
        aa=fmpz_poly([specialize(f,p,s)for f in A])
        bb=fmpz_poly([specialize(f,p,s)for f in B])
        assert aa.degree()==bb.degree()==4
        assert specialize(R,p,s)==aa.resultant(bb)
    return R

def build():
    late,old,d0,guards=scalar_inputs()
    R=bezout(late,old)
    d=coefficient(d0)[0]
    assert R.degrees()==(288,384)
    Z,rem=divmod(R,d)
    assert rem.is_zero() and Z.degrees()==(244,316)
    c,fs=Z.factor()
    assert Z==c*prod(f**m for f,m in fs)
    assert [(f.degrees(),m)for f,m in fs]==[
        ((108,168),1),((4,4),3),((4,8),3),
        ((0,1),16),((0,1),16),((0,4),16),
        ((1,0),16),((1,1),16),((1,0),16),((4,0),16)]
    for (f,m),(g,h) in zip(fs[1:],[
        ('N1',3),('Nprime_s',3),('s-1',16),('G(s)',16),('G(s)',16),
        ('p-1',16),('p-s',16),('G(p)',16),('G(p)',16)
    ]):
        assert m==h and not (dict(guards)[g]%f)
    L=fs[0][0]
    print('exact distinct q/x ratio factor: bidegree (108,168), diagonal and guards paid')
    E=runpy.run_path(str(HERE/'early.py'))['F']
    assert E.degrees()==(48,72)
    q=E.to_dict()
    coeff=[fmpz_poly([q.get((i,j),0)for j in range(73)])for i in range(49)]
    g=fmpz_poly()
    for a in coeff:g=g.gcd(a)
    assert g==fmpz_poly([1])
    J=fmpz_poly([a(2)for a in coeff])
    assert J.degree()==48
    u.irred(J//J.content(),(13,23,37,53))
    assert u.at(E,3,13)(9)==0 and u.at(L,3,13)(9)==1
    K=fq_default_ctx(13,degree=1)
    assert not isinstance(u.high_at(K,K(9),K(3))[0],str)
    print('no common component; exact witness (prime,p,s)=(13,9,3), offdiag 1')
    print('PASS: finite shared-final scalar projection, degree bound 15840')
    return L,E,u

if __name__=='__main__':
    build()
