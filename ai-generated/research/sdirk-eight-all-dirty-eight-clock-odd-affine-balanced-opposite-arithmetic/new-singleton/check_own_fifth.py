#!/usr/bin/env python3
"""Exact paid fifth exclusion for the literal return to the initial D after a new S."""
from sympy import QQ, Poly, cancel, factor_list, symbols
from sympy.polys.rings import ring
from check_small_charts import (G, rear_regular, rear_nodal, good_place, deg,
    FO,FL,base,HD,hpoly,strip,hor,s as st,u as ut,h as ht,C as ctx,Q)

u,w,Y=symbols('u w Y')
k=1+2*u-u*u; d=-2+u+4*u*u-u**3; c=4*u**3-12*u*u+3*u+2
f=(u-2)*(4*u*u+u-2); q=u**5-6*u**4+8*u**3+8*u*u-3*u-2
a=-(u-2)*(u*u+u-1); b=(u-2)*(u-1)**2/2
R=(d/2-a)*w+(a/2-b)*w*w+b*w**3/3-a/2+b/3
pol=cancel(3*k*R/(k*f+q*w))
pts=[0,u,2*u,w]; gg=[QQ.to_sympy(QQ(1,2)),k/2,-k*c/(2*d),pol]
T=gg[0]; prod=Y
for t,g in zip(pts[1:],gg[1:]):
    T=cancel(T+cancel((g-T.subs(Y,t))/prod.subs(Y,t))*prod)
    prod*=Y-t
T3=cancel(Poly(T,Y).coeff_monomial(Y**3))
S=cancel(T*Y-T3*prod)
assert Poly(S,Y).degree()<=3
for z,t in zip(gg,pts):
    assert cancel(T.subs(Y,t)-z)==0 and cancel(S.subs(Y,t)-t*z)==0
rt=[]
for W in (T,S):
    p=Poly(W,Y).integrate().as_expr()
    p=p-p.subs(Y,-1)
    aa=[cancel(p.subs(Y,t)/g) for t,g in zip(pts,gg)]
    D=cancel(sum(aa[i]/prod.diff(Y).subs(Y,t) for i,t in enumerate(pts)))
    rt.append((aa[0],D))
((r0,r),(s0,s))=rt
num,den=cancel(r*s0+s*(1-r0)).as_numer_denom()
factors=factor_list(num)[1]
P5,=tuple(p for p,j in factors if Poly(p,u,w).degree_list()==(6,3) and j==1)
assert Poly(num,u,w,domain=QQ).monic()==Poly(u**3*(u-1)**2*(u-2)*P5,u,w,domain=QQ).monic()
true=Poly(u*(w-u)*(w-2*u)*w*k*c*d*(k*f+q*w)*R,u,w,domain=QQ)
left=Poly(den,u,w,domain=QQ)
while left.total_degree()>0:
    g=left.gcd(true); assert g.total_degree()>0; left=left.exquo(g)

FV=ctx.from_dict({(0,i,j):Q(int(z.numerator),int(z.denominator))
                  for (i,j),z in Poly(P5,u,w,domain=QQ).terms()})
Hw=strip(FO.resultant(hor(FV,2,st+ht),'s'),(*base,HD))
assert deg(Hw)==(15,21,0)
Q2,=tuple(p for p,j in Hw.factor()[1] if deg(p)==(0,2,0) and j==1)
Q15,=tuple(p for p,j in Hw.factor()[1] if deg(p)==(15,15,0) and j==1)
assert Hw==Q2*Q15*(ut-1)**2*(ut-2)**2/(Q2*Q15).leading_coefficient()

places={
 'quadratic':{28:(17,4,11),42:(17,9,11)},
 'u=1':{4:(13,5,1),16:(23,8,1),3:(17,4,1),5:(13,11,1)},
 'u=2':{5:(13,11,2),14:(17,7,2)},
 'bidegree15':{321:(19,5,9),491:(17,3,0)},
}
expected={
 'quadratic':[28,42], 'u=1':[1,3,4,5,16], 'u=2':[1,5,14],
 'bidegree15':[3,12,321,491],
}
hgu=[q for q in base if deg(q)[1]==0]
for label,P in (('quadratic',Q2),('u=1',ut-1),('u=2',ut-2),('bidegree15',Q15)):
    pr=hpoly(strip(P.resultant(FL,'u'),hgu))
    ff=pr.factor()[1]
    assert sorted(f.degree() for f,e in ff)==expected[label] and all(e==1 for f,e in ff)
    for f,e in ff:
        degf=f.degree()
        if degf in places[label]:
            p,h0,u0=places[label][degf]
            good_place(f,p,h0,u0,FL,P,[*rear_regular,*rear_nodal])
            continue
        idx=10 if label in ('u=1','u=2') else 8
        hs=symbols('H')
        K=QQ.alg_field_from_poly(Poly(sum(hs**i*QQ.to_sympy(QQ.convert(f[i]))
                        for i in range(len(f))),hs,domain=QQ))
        UR,u0=ring('uu',K); eta=K.unit
        hp=[eta**i for i in range(1+max(deg(q)[0] for q in (P,FL,base[idx])))]
        def exact_u(q):
            dd={}
            for (i,j,k),a in q.to_dict().items():
                assert k==0
                dd[j,]=dd.get((j,),K.zero)+K.convert(QQ.convert(a))*hp[i]
            return UR.from_dict({j:a for j,a in dd.items() if a})
        g=exact_u(P).gcd(exact_u(FL))
        assert g.degree()==1 and g.gcd(exact_u(base[idx])).degree()==1
        print('own fifth exact h factor degree',degf, 'with impossible guard',('n(x_u)' if idx==10 else 'C(u)'),flush=True)
print('every actual new fourth S followed by the first D label is excluded')
