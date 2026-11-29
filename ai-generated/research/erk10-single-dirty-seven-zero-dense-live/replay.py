#!/usr/bin/env python3
"""Exact projection and local certificates for the regular dense z=7 chart.

See README.md for each physical premise. The projection is over QQ; the
single good reduction is a nonvanishing witness in a specified number
field, not a claim that a finite-field no-solution test proves QQ exclusion.
"""
import sympy as S
from sympy.external.gmpy import GROUND_TYPES

x,t,s,q,U,V=S.symbols("x t s q U V")
L=42*x**4-84*x**3+56*x*x-14*x+1
H=x*L
p,w=2*t,s*t

def moment(P):
    return S.expand(sum(c/S.Integer(k[0]+1) for k,c in
                       S.Poly(P,x).terms()))

def primitive(P):
    return S.expand(sum(c*x**(k[0]+1)/S.Integer(k[0]+1) for k,c in
                       S.Poly(P,x).terms()))

def clear(P,*vars):
    return S.Poly(P,*vars,domain=S.QQ).clear_denoms(convert=True)[1].primitive()[1].as_expr()

T5=x*(x-1)*(x-p)*(x-w)*(x-q)
B=[moment(x**j*T5) for j in range(5)]
D=clear(S.Matrix(3,3,lambda i,j:B[i+j]).det(),q,t,s)
E=clear(S.cancel((16*H.subs(x,w)-s**3*(3*s*s-15*s+20)*H.subs(x,p))/(t*s*(s-2))),t,s)
M=clear(moment(primitive(x*(x-t)*(x-p)*(x-w))*(1-x)**2*(x-q)**2),q,t,s)

def mod_poly(P,Y,vals,prime):
    return S.Poly(sum(modrat(c,prime)*Y**k[0] for k,c in
                      S.Poly(P.subs(vals),Y,domain=S.QQ).terms()),Y,modulus=prime)

def modrat(c,prime):
    a,b=map(int,S.Rational(c).as_numer_denom())
    return a*pow(b,-1,prime)%prime

def scalar_projection():
    Q=clear(S.resultant(D,M,q),t,s)
    R=clear(S.resultant(E,Q,t),s)
    facs=S.factor_list(R,s)[1]
    print("backend",GROUND_TYPES)
    print("degree D(q), M(q), E(t), Q(t,s), R(s):",
          S.degree(D,q),S.degree(M,q),S.degree(E,t),
          (S.degree(Q,t),S.degree(Q,s)), S.degree(R,s))
    print("factor degrees / multiplicities",
          [(S.degree(f,s),e) for f,e in facs],flush=True)
    assert [(int(S.degree(f,s)),e) for f,e in facs]==[(1,18),(4,2),(8,2),(57,1)]
    assert facs[0][0]==s
    assert clear(S.prod(f**e for f,e in facs),s)==R or clear(-S.prod(f**e for f,e in facs),s)==R
    assert (S.degree(D,q),S.degree(M,q),S.degree(E,t),
            S.degree(Q,t),S.degree(Q,s),S.degree(R,s))==(3,2,4,21,9,99)
    return Q,facs

if __name__=="__main__":
    Q,facs=scalar_projection()
    for f,e in facs:
        if S.degree(f,s) < 57: print("factor",S.degree(f,s), e, f,flush=True)
    for f,e in facs:
        if 1<S.degree(f,s)<57:
            field=S.QQ.algebraic_field(S.CRootOf(f,s,0))
            assert field.mod.degree()==S.degree(f,s)
            def field_t(P):
                return S.Poly.from_dict({
                    k:field([S.QQ.convert(z) for z in S.Poly(S.rem(c,f,s),s).all_coeffs()])
                    for k,c in S.Poly(P,t).terms()
                },t,domain=field)
            e_t,q_t=field_t(E),field_t(Q)
            aa,bb,g=e_t.gcdex(q_t)
            assert aa*e_t+bb*q_t==g
            h=field_t(H.subs(x,p))
            assert g.degree()==1 and h.rem(g).is_zero
            print("small field",S.degree(f,s),"t gcd degree",g.degree(),
                  "H(p) remainder",h.rem(g).as_expr(),flush=True)
    # The guards for the projected residual field; expanded symbolic data are omitted.
    f57=next(f for f,_ in facs if S.degree(f,s)==57)
    f67=mod_poly(f57,s,{},67)
    assert f67.degree()==57 and f67.is_irreducible
    print("degree-57 factor is irreducible modulo 67")
    assert modrat(S.LC(S.Poly(f57,s)),41)==21 and modrat(f57.subs(s,5),41)==0
    print("leading / residue",modrat(S.LC(S.Poly(f57,s)),41),modrat(f57.subs(s,5),41))
    e41=mod_poly(E,t,{s:5},41)
    q41=mod_poly(Q,t,{s:5},41)
    assert (e41.degree(),q41.degree())==(4,21) and e41.gcd(q41)==S.Poly(t-6,t,modulus=41)
    print("first local",e41.degree(),q41.degree(),e41.gcd(q41))
    d41=mod_poly(D,q,{s:5,t:6},41)
    m41=mod_poly(M,q,{s:5,t:6},41)
    assert (d41.degree(),m41.degree())==(3,2) and d41.gcd(m41)==S.Poly(q-21,q,modulus=41)
    print("second local",d41.degree(),m41.degree(),d41.gcd(m41))
    vals={s:5,t:6,q:21}
    b=[modrat(z.subs(vals),41) for z in B]
    print("moments",b,flush=True)
    # Choose a nonzero 2x2 minor of the first two unknown coefficients.
    umat=S.Matrix([[b[1],-b[0]],[b[2],-b[1]]])
    # First pair's actual pivot, independent of whether B_0 vanishes.
    pivot=int(umat.det())%41
    uu=int(umat.adjugate()[0,:].dot(S.Matrix([b[2],b[3]])))*pow(pivot,-1,41)%41
    vv=int(umat.adjugate()[1,:].dot(S.Matrix([b[2],b[3]])))*pow(pivot,-1,41)%41
    assert (b[3]*uu-b[2]*vv-b[4])%41==0
    assert (uu,vv,pivot)==(1,31,16)
    print("U,V and pivot",uu,vv,pivot)
    z=1-21
    sig1=2-uu+z
    sig2=1-uu+vv+z*(2-uu)
    polyB=6*x*x+(4*z-6*sig1)*x+(3*z*z-4*sig1*z+6*sig2)
    d3=S.Poly((x-21)*(x*x-uu*x+vv),x,modulus=41)
    rem=S.Poly(L*polyB.subs(x,1-x),x,modulus=41).rem(d3)
    tt,pp,ww=6,12,30
    gm=3*z*z-4*(2-uu)*z+6*(1-uu+vv)
    am=(1+21)*pow(2,-1,41)%41
    gzero=am*am-uu*am+vv
    gall=S.Matrix([[r,rem.eval(i),d3.eval(i)] for r,i in
                   zip([1,-4,-5*5*(5-2)],[tt,pp,ww])]).det()
    print("gate residues (middle, last, no zero)",gzero%41,gm%41,gall%41)

    assert (gzero%41,gm%41,gall%41)==(18,31,18)
    sparse=((4-5)*uu-6*tt)%41
    assert sparse==4
    print("sparse field gate",sparse)

    # Distinct-six r, eta=0: every candidate cubic root triple on the Lobatto hull.
    from itertools import combinations
    l227=S.Poly(L,x,modulus=227)
    roots=[i for i in range(227) if l227.eval(i)==0]
    assert len(roots)==4
    vals=[(p0,(4*P.eval(p0*pow(2,-1,227))+P.eval(p0))%227) for p0 in roots
          for triple in combinations([0]+[u for u in roots if u!=p0],3)
          for P in [S.Poly(S.prod(x-u for u in triple),x,modulus=227)]]
    assert len(vals)==16 and all(v for _,v in vals)
    print("eta=0 Lobatto residues",vals)
