#!/usr/bin/env python3
"""Seven-clock SDIRK10 triple, regular-end rank, and row-seven replays."""
import sympy as s
from sympy import symbols, Poly
from sympy.polys.agca.extensions import MonogenicFiniteExtension as Ext
from sympy.polys.rings import ring, PolyElement
from itertools import combinations
import sys


def solve_linear(rows,rhs,one=1):
    M=[list(a)+[v] for a,v in zip(rows,rhs)]
    for j in range(len(M)):
        i=next(i for i in range(j,len(M)) if M[i][j])
        M[j],M[i]=M[i],M[j]
        inverse=one/M[j][j]
        M[j]=[v*inverse for v in M[j]]
        for i in range(len(M)):
            if i!=j:
                M[i]=[v-w*M[i][j] for v,w in zip(M[i],M[j])]
    return [r[-1] for r in M]

def normalized_opening(u,star,one,zero,solve):
    kappa=lambda x:x*(-x+2)+1
    h=kappa(u)
    ih,i2,i3=one/h,one/2,one/3
    if star:
        xs=[zero,u,2-u]; zs=[one,h,h]; rows=[[],[u],[2-u,zero]]
    else:
        r=(u*(3*u-2)*2)/(-2+u+4*u*u-u**3)
        xs=[zero,u,2*u]; zs=[one,h,kappa(2*u)+r*u*2]; rows=[[],[u],[2*u-r,r]]
    assert all(zs)
    f=solve([[one,x,x*x] for x in xs],zs)
    def low(x,z):
        return [x,(z-kappa(x))*i2,((z-kappa(x))*(x-1)+x*(z*ih-1))*i3,x*z*ih]
    def delta(x,z):
        outputs=low(x,z)
        return outputs[3]-sum(v*p for v,p in zip(outputs[:3],f))
    return xs,zs,rows,f,low,delta

def fourth_bank(xs,zs,rows,s,z4,one,low,solve,dot):
    xs4,zs4=xs+[s],zs+[z4]
    e2=lambda x,z:[one,x,x*x,z]
    E2=[e2(x,z) for x,z in zip(xs4,zs4)]
    N=rows+[solve(list(map(list,zip(*[[one,x,x*x] for x in xs]))),low(s,z4)[:3])]
    i4=one/4
    J3=lambda t:(t**4-1)*i4-t**3
    p1,p2=[x**3 for x in xs4],[x*z for x,z in zip(xs4,zs4)]
    A=solve(E2,[(dot(r,p1)-J3(x))/z for r,x,z in zip(N,xs4,zs4)])
    B=solve(E2,[dot(r,p2)/z for r,z in zip(N,zs4)])
    def err(t,z):
        row=solve(list(map(list,zip(*E2))),low(t,z))
        return dot(row,p1)-J3(t)-z*dot(A,e2(t,z)), dot(row,p2)-z*dot(B,e2(t,z))
    return xs4,zs4,E2,N,J3,p1,p2,A,B,err

def old_factor_det(err,t,z,one,K,solve):
    vals=[err(t,K(i)) for i in (0,1,2)]
    W=[[K(i*i),K(i),one] for i in (0,1,2)]
    co1=solve(W,[q for q,_ in vals])
    co2=solve(W,[r for _,r in vals])
    assert not any(err(t,z))
    return co1[0]*co2[1]-co2[0]*co1[1],co1

interior = "--interior" in sys.argv[1:]

b=symbols('u')
shapes=[
 ('arith/no triple initially', 4*b**3-12*b*b-3*b+6,None),
 ('star/triple second',b**3-6*b*b+21*b-32,1),
 ('arith/triple first',64*b**3+31*b*b-24*b-12,0),
 ('arith/triple second',b**6-11*b**5+45*b**4-68*b**3-20*b*b+21*b+6,1),
 ('arith/triple third',4*b*b-12*b-3,2),
]

def run(label,f,initial,p):
    G=Poly(f,b,modulus=p)
    if G.degree()!=Poly(f,b).degree() or not G.is_sqf:
        raise ArithmeticError('deg or squarefree')
    checks=[]
    for F,m in G.factor_list()[1]:
        E=Ext(F.monic()); u=E.generator; K=lambda n:E.convert(n); one=E.one; zero=E.zero
        R,X=ring('X',E)
        def solve(rows,rhs):
            return solve_linear(rows,rhs,one)
        def dot(a,c):
            if any(isinstance(v,PolyElement) for v in list(a)+list(c)):
                return sum(R(u)*R(v) for u,v in zip(a,c))
            return sum((u*v for u,v in zip(a,c)),zero)
        def e2(x,z):return [one,x,x*x,z]
        inv5,inv10=one/K(5),one/K(10)
        xs,zs,N,f,low,delta=normalized_opening(u,label.startswith('star'),one,zero,solve)
        if initial is None:
            t=(u*(2*u-1)*5)/(2*(u-1)**2)
            s=t-1
            for x in xs:
                one/(s-x)
            z4=-delta(s,zero)/(delta(s,one)-delta(s,zero))
            t5=s
            if interior:
                reg=lambda var: var*f[1]+var*var*f[2]+f[0]
                ng=delta(X,reg(X))
                h0=X*(X-u)*(X-2*u)
                quo,rem=ng.div(h0)
                assert not rem and quo.degree()==0 and quo
        else:
            s0=xs[initial]
            assert delta(s0,one)!=delta(s0,zero)
            t=s0+one
            q=lambda y:y*y-y*t*(inv5*4)+t*t*inv10
            ii,jj=[i for i in range(3) if i!=initial]
            scale=zs[ii]/q(xs[ii]+one)
            assert q(xs[jj]+one)*scale==zs[jj]
            xnew=delta(X,q(X+1)*scale)
            dvd=(X-xs[ii])*(X-xs[jj])
            qs, rem=xnew.div(dvd)
            assert not rem
            assert qs.degree()==1
            s=-qs[(0,)]/qs[(1,)]
            assert s != s0
            one/((s-xs[ii])*(s-xs[jj]))
            z4=q(s+one)*scale
            t5=s0
            reg=lambda var:q(var+one)*scale
            h0=(X-xs[ii])*(X-xs[jj])*(X-s)
        assert z4 and z4-dot(f,[one,s,s*s])
        x4,z4s,E2,N,J3,p1,p2,A,B,err=fourth_bank(xs,zs,N,s,z4,one,low,solve,dot)
        nn=N[-1]
        if interior:
            rz=reg(X)
            tapes=solve(list(map(list,zip(*E2))),low(X,rz))
            Err=[dot(tapes,p1)-J3(X)-rz*dot(e2(X,rz),A),
                 dot(tapes,p2)-rz*dot(e2(X,rz),B)]
            ee=[]
            for F0 in Err:
                D0,mm=F0.div(h0)
                assert not mm and D0.degree()<=1
                ee.append(D0)
            det=ee[0].get((1,),zero)*ee[1].get((0,),zero)-ee[0].get((0,),zero)*ee[1].get((1,),zero)
            assert det
        y=z4 if initial is None else zs[initial]
        det,co1=old_factor_det(err,t5,y,one,K,solve)
        if det:
            checks.append((F.degree(),'old factor only'))
            continue
        assert initial is None and co1[0]
        y5=-co1[1]/co1[0]-y
        assert y5 and y5!=y
        assert err(t5,y5)==(zero,zero)
        nn5=solve(list(map(list,zip(*E2))),low(t5,y5))
        Xs=x4+[s]; Zs=z4s+[y5]
        def e3(x,z):
            return e2(x,z)+[x**3,x*z]
        def o3(x,z):
            return low(x,z)+[J3(x)+z*dot(A,e2(x,z)),z*dot(B,e2(x,z))]
        E3=list(map(list,zip(*(e3(x,z) for x,z in zip(Xs,Zs)))))
        picked=None
        for ids in combinations(range(6),5):
            trial=[E3[i] for i in ids]
            try:
                solve(trial,[zero]*5)
                picked=trial
                break
            except StopIteration:
                continue
        assert picked
        if interior:
            oo=o3(X,rz)
            n6r=solve(picked,[oo[i] for i in ids])
            # E3's unique omitted direction (X-s)(Z-f) vanishes
            # on the regular graph, so E3 interpolation there is exact.
            exprs=[([x**4 for x in Xs],(X**5+1)*(one/K(5))-X**4),
                   ([x*x*z for x,z in zip(Xs,Zs)],R.zero),
                   ([z*z for z in Zs],R.zero)]
            rr=[]
            for vals,model in exprs:
                nv=[(dot(n,vals)-model.evaluate(X,x))/z for n,x,z in zip(N+[nn5],Xs,Zs)]
                cc=solve(list(map(list,zip(*picked))),nv)
                zterm=[e3(X,rz)[i] for i in ids]
                err6=dot(n6r,vals)-model-rz*dot(zterm,cc)
                out,rem=err6.div(h0)
                assert not rem and out.degree()<=2
                rr.append(out)
            def gcd(f,g):
                while g:
                    g=g*(one/g.LC)
                    f,g=g,f.rem(g)
                return f*(one/f.LC)
            assert rr[1].degree()==rr[2].degree()==2
            assert gcd(rr[1],rr[2]).degree()==0
        j4=(s**5+1)/K(5)-s**4
        hh=[([x**4 for x in Xs],j4),
            ([x*x*z for x,z in zip(Xs,Zs)],zero),
            ([z*z for z in Zs],zero)]
        witnesses=[]
        for vals,model in hh:
            a0=(dot(nn,vals)-model)/y
            a1=(dot(nn5,vals)-model)/y5
            m=(a1-a0)/(y5-y)
            # Sign of the quadratic difference is irrelevant. Evaluate
            # at three trial z just to certify it's not the zero polynomial.
            def sixth(z):
                targets=o3(s,z)
                n6=solve(picked,[targets[i] for i in ids])
                return dot(n6,vals)-model-z*(a0+m*(z-y))
            assert sixth(y)==sixth(y5)==zero
            witnesses.append(tuple(sixth(K(k)) for k in (0,1,2)))
        assert any(any(q) for q in witnesses)
        checks.append((F.degree(),'sixth old factors only'))
    return checks

def edge_replay():
    for (name,F,slot), p, expect in zip(shapes,
            [19,17,17,19,17],
            [[(1,'sixth old factors only'),(2,'sixth old factors only')],
             [(1,'old factor only'),(2,'old factor only')],
             [(3,'old factor only')],[(6,'old factor only')],[(2,'old factor only')]]):
        got=run(name,F,slot,p)
        assert got==expect
        print(name, 'mod', p, ':', got)
    if interior:
        print('rank-five regular graph gates: all fifth determinants units; both sixth residual pairs coprime')

u,t=s.symbols('u t')
h=1+2*u-u*u; D=u**3-4*u*u-u+2; L=4*u**3-12*u*u+3*u+2
T3=4*u**3-12*u**2-3*u+6

def symbolic(name,j):
    yy=[s.S(1),1+u,3-u if name=='star' else 1+2*u]
    z=[s.S(1),h,h if name=='star' else h*L/D]
    C=3*t**3-5*sum(yy)*t*t+10*sum(x*y for x,y in combinations(yy,2))*t-30*s.prod(yy)
    i,k=[i for i in range(3) if i!=j]
    Q=lambda a,b:t*t-2*(a+b)*t+6*a*b
    P0=s.Poly(s.fraction(s.cancel(z[i]*Q(yy[j],yy[k])-z[k]*Q(yy[j],yy[i])))[0],t)
    content,R=P0.primitive()
    for f,e in s.Poly(content,u).factor_list()[1]:
        assert s.rem(u*h*(u-2),f.as_expr(),u)==0
    R=R.as_expr()
    res=s.Poly(s.resultant(C,R,t),u)
    assert res
    raw=next(s.Poly(r,t) for r in s.subresultants(C,R,t) if s.degree(r,t)==1)
    linear_content,lin=raw.primitive()
    assert s.degree(linear_content,u)==0
    factors=[]
    for P,m in res.factor_list()[1]:
        if P.degree()==1 and P.as_expr() in (u+1,2*u+1):
            assert s.rem(lin.nth(0),P.as_expr(),u)==0
            assert s.rem(lin.nth(1),P.as_expr(),u)!=0
            continue
        assert s.degree(s.gcd(P.as_expr(),lin.nth(1)),u)==0
        factors.append(P)
    return C,R,lin,factors

class Fail(Exception):
    pass

def row7_place(name,j,lin,poly,p):
    mod=s.Poly(poly.as_expr(),u,modulus=p)
    if mod.degree()!=poly.degree() or not mod.is_sqf: raise Fail('bad factor reduction')
    for F,m in mod.factor_list()[1]:
        E=Ext(F.monic()); K=E.convert; one=E.one; zero=E.zero; b=E.generator
        def ev(f):
            a=zero
            for c in s.Poly(f,u).all_coeffs():
                nn,dd=c.as_numer_denom()
                a=a*b+K(int(nn))/K(int(dd))
            return a
        tt=-ev(lin.nth(0))/ev(lin.nth(1))
        _=one/tt
        def solve(rows,rhs):
            return solve_linear(rows,rhs,one)
        def dot(a,c):
            return sum((v*w for v,w in zip(a,c)),zero)
        xs,zs,N,f,low,nDelta=normalized_opening(b,name=='star',one,zero,solve)
        for a,c in combinations(xs,2):
            one/(a-c)
        _=one/(nDelta(xs[j],one)-nDelta(xs[j],zero))
        s4=tt-1
        for x in xs:_=one/(s4-x)
        z4=-nDelta(s4,zero)/(nDelta(s4,one)-nDelta(s4,zero))
        _=one/z4
        if not z4-dot(f,[one,s4,s4*s4]): raise Fail('rank4')
        *_,err=fourth_bank(xs,zs,N,s4,z4,one,low,solve,dot)
        if all(old_factor_det(err,x,y,one,K,solve)[0]
               for x,y in [(s4,z4),(xs[j],zs[j])]):
            return F.degree()
    raise Fail('no good fixed-algebra factor')

def common_cubic(j,lin):
    T=5*u*(2*u-1)/(2*(u-1)**2)
    num=lambda e:s.fraction(s.cancel(e))[0]
    assert s.rem(num(lin.as_expr().subs(t,T)),T3,u)==0
    Y=[s.Integer(1),1+u,1+2*u]
    Z=[s.Integer(1),h,h*L/D]
    def q(y):return y*y-s.Rational(4,5)*T*y+s.Rational(1,10)*T*T
    assert all(s.rem(num(q(y)-q(1)*z),T3,u)==0 for y,z in zip(Y,Z))
    assert all(s.degree(s.gcd(num(v),T3),u)==0 for v in [u,h,D,u-1,u-2,q(1)])
    x=Y[j]-1
    al=2*(u-2)*(u*u+u-1)/D
    be=-(u-2)*(u-1)**2/D
    slope=x/h-al/2-be*(x-1+x/h)/3
    assert s.degree(s.gcd(num(slope),T3),u)==0
    for y in Y:
        W=s.cancel(y*(y-T)**2*(5*y-2*T)/(20*q(y))-(y-T))
        n,d=s.fraction(W)
        assert s.degree(s.gcd(n,T3),u)==s.degree(s.gcd(d,T3),u)==0


def no_initial():
    for mode,j,deg,p,expected in [
        ('star',1,[5],17,5),
        ('arith',0,[3,6],23,1),
        ('arith',1,[3,11],17,1),
        ('arith',2,[2,3],17,1),
    ]:
        C,R,lin,factors=symbolic(mode,j)
        assert [F.degree() for F in factors]==deg
        seen=None
        for F in factors:
            assert F.is_irreducible
            if F.degree()==3:
                assert F.as_expr()==T3
                common_cubic(j,lin)
            else:
                seen=row7_place(mode,j,lin,F,p)
        assert seen==expected
        print(mode,j+1,': fixed exact factor degrees',deg,
              '; both row5 determinants nonzero (residue degree',seen,'mod',p,')')
    print('shared cubic: exact graph identity and all three old-label corrections nonzero')

def initial():
    from math import prod
    from sympy import QQ
    from sympy.polys.fields import field
    from sympy.polys.rings import ring
    K,u=field('u',QQ)
    B,x=ring('X',K.to_domain())
    h=1+2*u-u*u;D=u**3-4*u*u-u+2;L=4*u**3-12*u*u+3*u+2
    def interp(xs,ys):
        return sum(prod((x-b)/(a-b) for k,b in enumerate(xs) if k!=j)*v
                   for j,(a,v) in enumerate(zip(xs,ys)))
    def ev(P,a):
        return sum(c*a**n if n else c for (n,),c in B(P).terms())
    def evu(z,u0):
        return z.numer.evaluate(0,QQ(u0))/z.denom.evaluate(0,QQ(u0))
    def strip(p,g):
        assert p
        while (f:=p.gcd(g)).degree()>0:
            p=p.exquo(f)
        return p
    def solve(rows,rhs):
        return solve_linear(rows,rhs,QQ(1))
    dot=lambda a,b:sum(v*w for v,w in zip(a,b))
    for name,j0 in [('star',0),('star',1),('arith',0),('arith',1),('arith',2)]:
        X,Z,N,fcoef,O,nd=normalized_opening(u,name=='star',K(1),K(0),
                                           lambda rows,rhs:solve_linear(rows,rhs,K(1)))
        t=1+X[j0]
        i,j=[i for i in range(3) if i!=j0]
        reg1,reg2=1+X[i],1+X[j]
        Q=lambda a,b:t*t-2*t*(a+b)+6*a*b
        nn=t*(3*t*t-5*t*(reg1+reg2)+10*reg1*reg2)
        dd=5*Q(reg1,reg2)
        assert strip(nn.numer.gcd(dd.numer),t.numer).degree()==0
        w=nn/dd; fresh=w-1; f=B.from_dict({(i,):v for i,v in enumerate(fcoef)})
        p0=(u*h*(D if name=="arith" else K(1))*t*dd*prod(Z)*prod(fresh-v for v in X)).numer
        if name=='star':
            p0*=((u-1)*(u-2)).numer
        def n(F,x,z):
            return dot([B(F).get((i,),K(0)) for i in range(3)],O(x,z)[:3])
        def slope(x):
            return nd(x,K(1))-nd(x,K(0))
        bank=[]
        for G,J in [(lambda x,z:x**3,lambda x:(x**4-1)/4-x**3),
                    (lambda x,z:x*z,lambda x:K(0))]:
            G0=interp(X,[G(a,b) for a,b in zip(X,Z)])
            Q0=interp(X,[(dot(row,[G(a,b) for a,b in zip(X,Z)])-J(a))/b
                         for row,a,b in zip(N,X,Z)])
            bank.append((G,J,G0,Q0))
        rank_losses=[]
        zero_forces=[]
        def fresh_fourth(allowed,z4,old_indices,repeat_new):
            assert allowed.gcd(z4.numer).degree()==0
            d4=z4-ev(f,fresh)
            lost=allowed.gcd(d4.numer)
            if lost.degree():
                assert (name,j0)==('arith',1 if not repeat_new else 2)
                assert strip(lost,((u-1)*(u-2) if not repeat_new else u-2).numer).degree()==0
                if not repeat_new:
                    for u0,want in [(1,QQ(29,4)),(2,QQ(12,5))]:
                        xx=[evu(z,u0) for z in X+[fresh]]
                        zz=[evu(z,u0) for z in Z+[z4]]
                        ro=[[evu(z,u0) for z in n0] for n0 in N]
                        o=[evu(z,u0) for z in O(fresh,z4)[:3]]
                        ro.append(solve([[a**k for a in xx[:3]] for k in range(3)],o))
                        cand=[(dot(n0,[a**3 for a in xx])-((a**4-1)/4-a**3))/b
                              for n0,a,b in zip(ro,xx,zz)]
                        cfin=sum(v/prod(a-b for k,b in enumerate(xx) if k!=i)
                                 for i,(a,v) in enumerate(zip(xx,cand)))
                        assert cfin==want
                        rank_losses.append(u0)
                else:
                    assert evu(t,2)==5 and evu(fresh,2)!=0
                    assert all(evu(v,2)==1 for v in Z+[z4])
                    rank_losses.append(2)
                allowed=strip(allowed,lost)
            if allowed.degree()==0:return
            terms=[]
            for G,J,G0,Q0 in bank:
                a=(G(fresh,z4)-ev(G0,fresh))/d4
                b=((n(G0,fresh,z4)-J(fresh))/z4-ev(Q0,fresh))/d4
                def at(x):
                    v=n(G0,x,K(1))-n(G0,x,K(0))+a*slope(x)-ev(Q0,x)
                    return b,v
                terms.append([at(x) for x in old_indices])
            for (a,b),(c,d) in zip(*terms):
                assert allowed.gcd((a*d-b*c).numer).degree()==0
        for rr,jj in [(i,j),(j,i)]:
            zw=Z[jj]*Q(1+X[rr],w)/Q(reg1,reg2)
            guard=p0*zw.numer
            allowed=strip(nd(fresh,zw).numer,guard)
            fresh_fourth(allowed,zw,[X[j0],X[rr]],False)
            for s0,k,other in [(X[j0],j0,rr),(X[rr],rr,j0)]:
                allowed=strip(slope(s0).numer,guard)
                if not allowed.degree():continue
                coeff=[]
                for G,J,G0,Q0 in bank:
                    t0=(n(G0,s0,K(0))-J(s0))/Z[k]
                    a=G(s0,K(1))-G(s0,K(0))
                    def A(x,z):
                        return n(G0,x,z)+a*nd(x,z)-J(x)-z*ev(Q0,x)
                    old=A(X[other],K(1))-A(X[other],K(0))
                    coeff.append((old,t0,A(fresh,zw),zw*t0*(zw-ev(f,fresh))))
                (a,b,c,d),(e,f0,g,k)=coeff
                assert allowed.gcd((a*f0-b*e).numer).degree()==0
                exceptional=allowed.gcd((c*k-d*g).numer)
                if exceptional.degree():
                    assert (name,j0,rr)==('arith',1,0)
                    u0=1 if other==rr else 2
                    assert exceptional==(u-u0).numer
                    assert evu(c,u0)==(QQ(-226954,50625) if u0==1 else QQ(-229824,625))
                    assert evu(d,u0)==0
                    zero_forces.append(u0)
        allowed=strip((Z[i]*Q(w,reg2)-Z[j]*Q(w,reg1)).numer,p0)
        if allowed.degree():
            assert allowed.gcd(slope(X[j0]).numer).degree()==0
            assert allowed.gcd(slope(fresh).numer).degree()==0
            zw=-nd(fresh,K(0))/slope(fresh)
            fresh_fourth(allowed,zw,[X[j0],fresh],True)
        assert rank_losses==([1,2] if (name,j0)==('arith',1) else [2] if (name,j0)==('arith',2) else [])
        assert zero_forces==([1,2] if (name,j0)==('arith',1) else [])
        print(name,'initial triple row',j0+1,': both old regular repeats and new repeat excluded')

if sys.argv[1:] == ['--row-seven-initial']:
    initial()
elif sys.argv[1:] == ['--row-seven-no-initial']:
    no_initial()
else:
    edge_replay()
