"""Exact cardinal gate identities and guarded real exceptional fibres."""
import sympy as S
x,y,d,z=S.symbols('x y d z')
R=lambda u:u*u*(u-1)
Q=lambda a,o,p:R(z)*(z-o)*(z-p)/(R(a)*(a-o)*(a-p))
Cx,Cy,Cd=(Q(x,y,d),Q(y,x,d),Q(d,x,y))
R0=R(z)*(z-x)*(z-y)*(z-d)
rho=-R(y)*(y-d)/(R(x)*(x-d))
a=(y-z)/(y-x); b=(z-x)/(rho*(y-x))
derivative_at=lambda p,u:S.diff(p,z).subs(z,u)
G=lambda p:S.factor(derivative_at(p,y)-rho*derivative_at(p,x))
sx=S.factor(-G(Cx)/(G(Cd)*a.subs(z,d)))
sy=S.factor(-G(Cy)/(G(Cd)*b.subs(z,d)))
W=lambda p:S.factor(derivative_at(p,d)-sx*derivative_at(p,x))
P=Cx+sx*a.subs(z,d)*Cd; U=Cy+sx*b.subs(z,d)*Cd
wx,wy,w0=map(W,[P,U,R0])
lead=S.factor(S.diff(a,z)*wy-S.diff(b,z)*wx)
endpoint= S.factor((a*wy-b*wx).subs(z,1))
next_after_old=S.factor(S.diff(a,z)*derivative_at(U,1)-S.diff(b,z)*derivative_at(P,1))
U0=R(z)*(36*z*z-59*z+21)/180
V0=R(z)*z*(3*z-2)/90
L=derivative_at(V0,x)*U0-derivative_at(U0,x)*V0
old=S.factor(L.subs(z,y)/L.subs(z,x))
dn=S.factor((old*R(x)*x+R(y)*y)/(old*R(x)+R(y)))
K=50*x*x*y*y-60*x*x*y+15*x*x-60*x*y*y+75*x*y-20*x+15*y*y-20*y+6
cub=35*x**3-60*x*x+30*x-4
quad=25*x*x-30*x+6

def identities():
    assert S.cancel(G(Cd)+R(y)*(x-y)**2/(R(d)*(x-d)**2*(y-d)))==0
    rhs=2*(x-y)*K*dn**2*(dn-1)*(dn-y)/(x*x*(x-1)*y*(y-1)*S.denom(dn))
    assert S.factor((sx-sy).subs(d,dn)-rhs)==0
    # The derivative at d of ((P b - U a) w0 + (a wy - b wx) R0).
    # At d, expand P(d)=sx*a(d), U(d)=sx*b(d), and substitute W.
    factor=sx*((derivative_at(P,x)*b-derivative_at(U,x)*a+a*S.diff(b,z)-b*S.diff(a,z)).subs(z,d))*w0
    assert S.factor(factor+(a*wy-b*wx).subs(z,d)*sx*derivative_at(R0,x))==0
    print('Exact first compatibility K; second determinant has a double factor at d.')

def subs_num(f):
    p=S.Poly(f,d,domain=S.QQ[x,y]);deg=p.degree()
    nx,dx=map(lambda t:S.Poly(t,x,y,domain=S.QQ),S.fraction(dn))
    ans=sum(S.Poly(a,x,y,domain=S.QQ)*nx**j[0]*dx**(deg-j[0])for j,a in p.terms())
    return ans.as_expr()

def remove_clock_guards(f,allowed):
    p=S.numer(S.factor(f)); ff=S.factor_list(p)[1]
    def mono(f):return S.Poly(f,d,x,y,domain=S.QQ).monic().as_expr()
    omitted=set(mono(g)for g,k in ff if S.Poly(g,x,y,d).total_degree()<2)
    assert omitted==set(map(mono,allowed))
    return S.prod(g**k for g,k in ff if S.Poly(g,x,y,d).total_degree()>=2)

def quotient_fibres(target,allowed):
    f=subs_num(remove_clock_guards(target,allowed));
    pK=S.Poly(K,y,domain=S.QQ[x]);fv=S.Poly(f,y,domain=S.QQ[x]);
    facets=S.factor_list(S.resultant(pK,fv,y))[1]
    print('Projected exact resultant:',[(str(p),v)for p,v in facets],flush=True)
    output=[]
    for p,_ in facets:
        if p in (x,x-1) or not S.Poly(p,x).intervals():continue
        a0=S.CRootOf(p,0);A=S.QQ.algebraic_field(a0);X=A.from_sympy(a0)
        def eval1(q):
            ans=A.zero
            for c in S.Poly(q,x,domain=S.QQ).all_coeffs(): ans=ans*X+A.convert(c)
            return ans
        def ypoly(q):
            return S.Poly.from_list([eval1(v)for v in S.Poly(q,y).all_coeffs()],y,domain=A)
        w=S.gcd(ypoly(K),ypoly(f)).monic()
        for v,_ in w.factor_list()[1]:
            def live(q):return q is not None and not q.is_zero
            def rat(q):
                n,m=map(ypoly,S.fraction(q));n=n.rem(v);m=m.rem(v)
                return (n*m.invert(v)).rem(v) if live(m) else None
            dc=rat(dn);rc=rat(old);yc=ypoly(y).rem(v);xc=ypoly(x);o=ypoly(1)
            if not all(map(live,[yc,yc-o,yc-xc,dc,rc])):continue
            if not all(live(dc-t)for t in [o,xc,yc]):continue
            def direct(f):
                n,m=S.fraction(S.factor(f));
                def evald(p):
                    return sum(ypoly(u).rem(v)*dc**j[0]for j,u in S.Poly(p,d).terms()).rem(v)
                m0=evald(m)
                assert live(m0)
                return (evald(n)*m0.invert(v)).rem(v)
            assert all(direct(q).is_zero for q in [K,sx-sy])
            assert live(direct(sx))
            if p==cub:
                assert v.degree()==2 and direct(d+x+y-S.Rational(12,7)).is_zero
                assert all(direct(q).is_zero for q in [wx,wy,w0,lead,endpoint])
                assert direct(derivative_at(R0,1)-S.Rational(1,35)).is_zero
                assert live(direct(next_after_old))
            elif p==quad:
                assert v.degree()==1 and direct(w0).is_zero and live(direct(endpoint))
            else:
                raise AssertionError('unexpected live real fibre')
            output.append(p)
    return output

if __name__=='__main__':
    identities()
    c=quotient_fibres(lead,[d,x-d]);w=quotient_fibres(w0,[d,d-1,x-d,y-d])
    assert c==[cub] and w==[quad,cub]
    assert len(S.Poly(cub,x).intervals())==3
    print('Every live scalar-wedge zero is cubic; its entire first new V6 evaluation vanishes.')
    print('The only other live singular fibre is quadratic with a nonzero endpoint cross-product.')
    print('Exact cubic post-truthful-clock wedge-leading coefficient nonzero in all embeddings.')
