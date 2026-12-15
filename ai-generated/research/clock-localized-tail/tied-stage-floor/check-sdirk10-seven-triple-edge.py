#!/usr/bin/env python3
"""Seven-clock SDIRK10 triple-edge replay; --interior adds rank-five graph gates."""
from sympy import symbols, Poly
from sympy.polys.agca.extensions import MonogenicFiniteExtension as Ext
from sympy.polys.rings import ring, PolyElement
from itertools import combinations
import sys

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
            M=[list(ar)+[r] for ar,r in zip(rows,rhs)]
            for j in range(len(M)):
                i=next(i for i in range(j,len(M)) if M[i][j])
                M[j],M[i]=M[i],M[j]
                inv=one/M[j][j]
                M[j]=[v*inv for v in M[j]]
                for i in range(len(M)):
                    if i!=j:
                        M[i]=[v-w*M[i][j] for v,w in zip(M[i],M[j])]
            return [r[-1] for r in M]
        def dot(a,c):
            if any(isinstance(v,PolyElement) for v in list(a)+list(c)):
                return sum(R(u)*R(v) for u,v in zip(a,c))
            return sum((u*v for u,v in zip(a,c)),zero)
        def e2(x,z):return [one,x,x*x,z]
        def kapa(x):return (x*(-x+2)+1)
        hm=kapa(u)
        inv2=one/K(2); inv3=one/K(3); inv4=one/K(4)
        inv5=one/K(5); inv10=one/K(10); invh=one/hm; _=one/u
        star=label.startswith('star')
        if star:
            xs=[zero,u,2-u]; zs=[one,hm,hm]; N=[[],[u],[2-u,zero]]
        else:
            r=(u*(3*u-2)*2)/(-2+u+4*u*u-u**3)
            xs=[zero,u,2*u]; zs=[one,hm,kapa(2*u)+r*u*2]; N=[[],[u],[2*u-r,r]]
        assert all(zs)
        f=solve([[one,x,x*x] for x in xs],zs)
        def low(x,z):
            return [x,(z-kapa(x))*inv2,((z-kapa(x))*(x-1)+x*(z*invh-1))*inv3,x*z*invh]
        def delta(x,z):
            q=low(x,z)
            return q[3]-sum(e*a for e,a in zip(q[:3],f))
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
        x4=xs+[s];z4s=zs+[z4]
        E2=[e2(x,z) for x,z in zip(x4,z4s)]
        nn=solve(list(map(list,zip(*[[one,x,x*x] for x in xs]))),low(s,z4)[:3])
        N=N+[nn]
        J3=lambda t:(t**4-1)*inv4-t**3
        p1=[x**3 for x in x4];p2=[x*z for x,z in zip(x4,z4s)]
        A=solve(E2,[(dot(row,p1)-J3(x))/z for row,x,z in zip(N,x4,z4s)])
        B=solve(E2,[dot(row,p2)/z for row,z in zip(N,z4s)])
        def err(t,z):
            row=solve(list(map(list,zip(*E2))),low(t,z))
            return dot(row,p1)-J3(t)-z*dot(A,e2(t,z)), dot(row,p2)-z*dot(B,e2(t,z))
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
        vals=[err(t5,K(i)) for i in (0,1,2)]
        co1=solve([[K(i*i),K(i),one] for i in (0,1,2)],[q for q,r in vals])
        co2=solve([[K(i*i),K(i),one] for i in (0,1,2)],[r for q,r in vals])
        y=z4 if initial is None else zs[initial]
        assert err(t5,y)==(zero,zero)
        if co1[0]*co2[1]-co2[0]*co1[1]:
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
