"""All original crosses, exact guarded rational-function identities and finite exceptions."""
from math import prod
from sympy import QQ, Poly, Rational, factor, factor_list, solve
from sympy.polys.fields import field
from sympy.polys.agca.extensions import MonogenicFiniteExtension as Extension
from flint import fmpz_mpoly_ctx

def parts(F,t,w,g,h):
    o=F(1)
    ns=[o,t,w]; q=[o,g,h]
    sep=lambda i:prod((ns[i]-u for j,u in enumerate(ns) if i!=j),start=o)
    I3=lambda p,y:sum(q[i]*p(v)*y*prod((y-u for j,u in enumerate(ns)if j!=i),start=o)/(v*sep(i)) for i,v in enumerate(ns))
    V=lambda i,y:y**4/4-sum(v for j,v in enumerate(ns)if i!=j)*y**3/3+prod((v for j,v in enumerate(ns)if i!=j),start=o)*y*y/2
    P=lambda y:sum(V(i,y)/(q[i]*sep(i))for i in range(3))
    L=lambda y:sum(ns[i]*V(i,y)/(q[i]*sep(i))for i in range(3))
    K=lambda y:(1+t+w)*y**4/4-(t+w+t*w)*y**3/3+t*w*y*y/2-y**5/5
    return P,L,K,I3

def first_reads(F,t,g):
    o=F(1)
    G=lambda y:(1+t)*y**3/3-t*y*y/2-y**4/4
    I2=lambda p,y:p(o)*y*(y-t)/(1-t)+g*p(t)*y*(y-1)/(t*(t-1))
    return G,I2

def crosses(F,t,w,g,h,x):
    P,L,K,I3=parts(F,t,w,g,h)
    C=x**3*(x-1)*(x-t)*(x-w)
    return tuple(((f(x)*I3(q,x)-q(x)*I3(f,x))/C).numer.as_expr()
                 for f,q in [(P,L),(P,K),(L,K)])

def aligned():
    F,t,g,x=field('t g x',QQ)
    D=(g*t-1)**2+2*g*(t-1)**2
    w=(g*t-1)*(g*t*t-1)/D
    G,I2=first_reads(F,t,g)
    U=g*g*t*t+8*g*t*t-18*g*t+8*g+1
    b=(1/g-1)/(t-1);a=1-b
    H=lambda y:a*y*y/2+b*y**3/3
    assert H(w)/w**2==(g*t-1)*U/(6*g*(t-1)*D)
    assert I2(H,w)/w==(g*t-1)*(g*t+1)/(6*g*(t-1))
    assert I2(H,w)*G(w)==I2(G,w)*H(w)
    T,g0=t.as_expr(),g.as_expr()
    assert factor(U.as_expr().subs(g0,-1/T)+4*(2*T-1)*(T-2)/T)==0
    w0=w.as_expr().subs(g0,-1/T)
    assert w0.subs(T,2)==2 and w0.subs(T,QQ(1,2))==1
    h=I2(H,w)/H(w)
    P,L,K,I3=parts(F,t,w,g,h)
    assert I3(P,x)==I2(P,x)
    C=x**3*(x-1)*(x-t)*(x-w)
    N=g**3*t**4+g*g*(17*t**4-51*t**3+46*t*t-15*t)+g*(15*t**3-46*t*t+51*t-17)-1
    assert P(x)*I3(K,x)-K(x)*I3(P,x)==C*D*(x-w)*N/(60*g*(t-1)**3*(g*t+1)*U)
    assert P(x)*I3(L,x)-L(x)*I3(P,x)==C*(g-1)*(g*t-1)*D*(x-w)/(4*g*(t-1)**2*(g*t+1)*U)
    assert factor(N.as_expr().subs(g0,1)-18*(T-1)**3*(T+1))==0
    assert factor(w.as_expr().subs(g0,1)-(T+1)/3)==0

F,t0,w0,g0,x0=field('t w g x',QQ)
G0,I20=first_reads(F,t0,g0)
h0=I20(G0,w0)/G0(w0)
t,w,g,x=map(lambda u:u.as_expr(),(t0,w0,g0,x0))
cols=[Poly(p,x)for p in crosses(F,t0,w0,g0,h0,x0)]
assert [q.degree() for q in cols]==[1,2,2]
M=fmpz_mpoly_ctx.get(['t','g','w','x'])
def fl(e):
    p=Poly(e,t,g,w,x)
    assert all(c.q==1 for _,c in p.terms())
    return M.from_dict({m:int(c)for m,c in p.terms()})
def sy(e):
    return sum((int(c)*t**i*g**j*w**k*x**l for (i,j,k,l),c in e.to_dict().items()),start=0)

S=g*t*t-2*g*t+2*t-1
Z=t**4*g*g-2*t**3*g*g-4*t**3*g+10*t*t*g-4*t*g-2*t+1
U=t*t*g*g+8*t*t*g-18*t*g+8*g+1
D=2*t**4*g*g-t**3*g*g-8*t**3*g+14*t*t*g-8*t*g-t+2
F1=(g*t-1)*(g*t*t-1)-((g*t-1)**2+2*g*(t-1)**2)*w
GN,GD=h0.numer.as_expr(),h0.denom.as_expr()
assert factor(GN-g*t*t*(t-2)*(w-1)-(2*t-1)*(w-t))==0
assert factor(GD-w*(t-1)*(4*t*w-6*t-3*w*w+4*w))==0
A,B=map(fl,cols[0].all_coeffs())
K0,K1,K2=[fl(cols[2].nth(j))for j in range(3)]
R=fl(cols[0].as_expr()).resultant(fl(cols[1].as_expr()),'x')
H,r=divmod(R,fl(-8*w*(4*t*w-6*t-3*w*w+4*w)*GN*F1))
assert r.is_zero() and H.degrees()==(8,4,3,0) and len(H.to_dict())==72
J=K2*B**2-K1*A*B+K0*A**2
def facprod(scale,terms):
    return prod((fl(p)**n for p,n in terms),start=fl(scale))
assert H.resultant(J,'w')==facprod(-859963392,[
    (D,1),(g-1,2),(U,2),(g,3),(t-2,3),(2*t-1,3),
    (S,3),(t*g-1,4),(t,6),(t-1,6),(Z,18)])
assert A.resultant(B,'w')==facprod(-144,[
    (g-1,1),(S,1),(t,2),(t*g-1,2),(Z,4)])
E0=[sy(A),sy(B)]
E1=[sy(H),sy(J)]

# For A nonzero, excluding F1 first leaves eight exact parameter factors.
# In each tuple use one known nonzero target, not an arbitrary polynomial.
Q16=16*t*t-49*t+16
Q32=32*t*t-83*t+32
Q4=4*t*t-19*t+4
Q1=t*t-4*t+1
Reg=[('D', D,w,1,{2*t-1,t,t-1,t-2}),
     ('U', U,GD,2,{Q16,Q32,t,t-1}),
     ('Z', Z,E0[0],2,{2*t-1,t,t-1,t-2}),
     ('S', S,w,1,{Q16,2*t-1,Q4,t,t-1,t-2}),
     ('g=1',g-1,E0[0],1,{2*t-1,t,t-1,t-2,Q1}),
     ('tg=1',t*g-1,w,1,{2*t-1,t,t-1,t-2}),
     ('t=2',t-2,w-t,1,{2*g+1,2*g-1,g,g-1}),
     ('t=1/2',2*t-1,w-1,1,{g,g+2,g-1,g-2})]
Zero=[('Z',Z,GN,2,{t,t-1,t-2}),
      ('g=1',g-1,F1,1,{t,Q1}),
      ('S',S,w,1,{2*t-1,t,t-1,t-2}),
      ('tg=1',t*g-1,w,1,{t,t-1})]

def ext(p):
    T=Extension(p.monic())
    assert T.is_Field
    T.quo=T.exquo=lambda f,g:f/g
    return T

def make(f):
    V=QQ.frac_field(t)
    p=Poly(f,g,domain=V)
    d=p.degree()
    l=p.LC()
    if d==0:
        p=Poly(f,t,domain=QQ)
        assert p.degree()==1
        v=-p.nth(0)/p.nth(1)
        return QQ.frac_field(g),g,lambda z:z.subs(t,v),1
    if d==1:
        v=-p.nth(0)/p.nth(1)
        return V,t,lambda z:z.subs(g,v),l
    assert d==2
    disc=factor(p.nth(1)**2-4*p.nth(2)*p.nth(0))
    assert any(k%2 for v,k in factor_list(disc,t)[1] if Poly(v,t).degree()>0)
    return ext(p),t,lambda z:z,l

def gcd(a,b):
    while not b.is_zero:
        a,b=b,a.rem(b.monic())
    return a.monic()

def bgcd(a,b):
    T=a.domain
    Z,O=(Poly(i,w,domain=T)for i in (0,1))
    u,v,s,t0=O,Z,Z,O
    while not b.is_zero:
        z=T.one/b.rep.LC()
        b0=b.mul_ground(z)
        s0,t1=s.mul_ground(z),t0.mul_ground(z)
        q,r=a.div(b0)
        a,b=b0,r
        u,s=s0,u-q*s0
        v,t0=t1,v-q*t1
    z=T.one/a.rep.LC()
    return a.mul_ground(z),u.mul_ground(z),v.mul_ground(z)

def under_f(item,equations):
    name,f,required,n,expected=item
    T,base,sub,lc=make(f)
    def wp(q):return Poly(sub(q),w,domain=T)
    D0,D1=map(wp,equations)
    M=wp(required)
    B,U,V=bgcd(D0,D1)
    assert B==U*D0+V*D1 and not M.is_zero
    q=(M**n).exquo(B)
    U,V=[r*q for r in (U,V)]
    assert M**n==U*D0+V*D1
    den=set()
    def add_factors(v):
        den.update(e for e,k in factor_list(v,base)[1])
    add_factors(lc)
    for p in [D0,D1,M,U,V]:
        for cf in p.rep.to_list():
            for v in (cf.rep.to_list() if isinstance(T,Extension) else [cf]):
                add_factors(v.denom.as_expr())
    assert expected==den,(name,expected,den)
    return base,den

def remove(H,checks):
    for p in checks:
        while H.degree()>0:
            d=gcd(H,p)
            if d.degree()==0:break
            H=H.exquo(d)
    return H

def native_fibre(T,sub,lead):
    def wp(q):return Poly(sub(q),w,domain=T)
    GDS=[w,w-1,w-t,GN,GD,F1]+([E0[0]] if lead else [])
    H=gcd(*map(wp,E1 if lead else E0))
    assert not H.is_zero
    assert remove(H,map(wp,GDS)).degree()==0

def fixed_t(f,a,lead):
    K=QQ if a.is_Rational else QQ.algebraic_field(a)
    sub_t=lambda q:q.subs(t,a)
    p=Poly(sub_t(f),g,domain=K)
    assert not p.is_zero
    count=0
    for z,m in p.factor_list()[1]:
        if z.degree()==1:
            b=-z.nth(0)/z.nth(1)
            if b==0:continue
            sub=lambda q:sub_t(q).subs(g,b)
            T=K
        else:
            T=ext(z)
            sub=sub_t
        native_fibre(T,sub,lead)
        count+=1
    return count

def coverage():
    # All finite exceptional parameter factors come *from the verified*
    # denominators above. Adding a new one requires a corresponding native check.
    C=0
    for lead,table in [(True,Reg),(False,Zero)]:
        for item in table:
            base,den=under_f(item,E1 if lead else E0)
            if base==g:
                f=Poly(item[1],t)
                a=-f.nth(0)/f.nth(1)
                for d in den:
                    p=Poly(d,g)
                    assert p.degree()==1
                    b=-p.nth(0)/p.nth(1)
                    if b==0:continue
                    native_fibre(QQ,lambda q:q.subs({t:a,g:b}),lead)
                    C+=1
            else:
                for d in den:
                    if d in (t,t-1):continue
                    if lead and d in (t-2,2*t-1):continue # other proved branches
                    a=solve(d,t)[0]
                    p=Poly(d,t)
                    assert p.degree()<=2 and p.is_irreducible
                    C+=fixed_t(item[1],a,lead)
    assert C==14,C
    print('12 verified guarded Bezout transports, with 14 finite residue-field checks and all conjugates')

if __name__=='__main__':
    aligned()
    print('Original aligned third factor is impossible by the three true fourth-receiver reads')
    print('Exact 72-term cubic projection, all three original crosses and both leading-coefficient strata')
    coverage()
