#!/usr/bin/env python3
"""Terminal-live pivot, actual column identities, and three proper-clock polynomials."""
from hashlib import sha256
from itertools import permutations
from json import loads
from os import environ,pathsep
from pathlib import Path
from sys import argv

from flint import fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx
from sympy import Matrix, Poly, cancel, expand, resultant, symbols
from sympy.polys.domains import QQ
from sympy.polys.fields import field
from sympy.polys.rings import ring

CMP="dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-comparison-norm"

def source():
    here=Path(__file__).resolve().parent
    pins=dict(line.split("\t") for line in (here/"PINNED.tsv").read_text().splitlines()[1:])
    roots=tuple(Path(r).resolve() for r in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep))
    dep=next(r/CMP for r in roots if (r/CMP/"SHA256SUMS").is_file() and
             sha256((r/CMP/"SHA256SUMS").read_bytes()).hexdigest()==pins[CMP])
    manifest=dict((n,h) for h,n in (s.split(maxsplit=1)
                                    for s in (dep/"SHA256SUMS").read_text().splitlines()))
    payload=(dep/"replay.py").read_bytes()
    assert sha256(payload).hexdigest()==manifest["replay.py"]
    ns={"__name__":"checked_comparison_norm"}
    exec(compile(payload,CMP+"/replay.py","exec"),ns)
    return ns

def pivots(cmp,direct):
    x,a,b=symbols("x a b")
    def J(p,y=1):
        return sum(c*y**(i+1)/(i+1) for (i,),c in Poly(p,x).terms())
    P=x*(x-a); G=P*(x-b)
    N=[J(G*x**j) for j in range(4)]
    R0=Matrix([N[:3],N[1:],[1,x,x*x]]).det()
    ha,hb=[J(G*R0,y) for y in (a,b)]
    g=[ha*J(G*x**i,b)-hb*J(G*x**i,a) for i in range(2)]
    B=ha*(J(P,b)-(1-b)*P.subs(x,b))-hb*J(P,a)
    E=expand(210*((1-b)*G.subs(x,1)**2-J(G**2)))
    C=[cancel(108864000*expand((N[i+1]-b*N[i])*B-N[0]*g[i])/(a**3*b*(a-b)))
       for i in range(2)]
    assert all(c.is_Integer for v in [E]+C for c in Poly(v,a,b).coeffs())
    def res(A,B):
        if not direct:
            return expand(resultant(A,B,b))
        left,right=Poly(A,b).all_coeffs(),Poly(B,b).all_coeffs()
        m,n=len(left)-1,len(right)-1
        syl=[([0]*i+left+[0]*(n-1-i)) for i in range(n)]
        syl+=([0]*i+right+[0]*(m-1-i) for i in range(m))
        return expand(Matrix(syl).det(method="domain-ge"))
    def f(c):
        return Poly.from_list(c,a)
    A=f([352800,-1822800,3927875,-4559730,3070080,-1197040,250608,-21792])
    D=f([35280,-182280,398930,-478989,340572,-143392,33120,-3240])
    K=f([1620675,-30792825,182287350,-564950155,1081399620,-1377245695,
         1214210242,-758813202,341543104,-112086436,27069000,-4780600,576000,-36000])
    e=(7*a*a-7*a+2)**2
    assert res(C[0],E)==expand(12700800*(a-1)**8*e*A.as_expr()*K.as_expr())
    assert res(C[1],E)==expand(2667168000*(a-1)**10*e*D.as_expr()*K.as_expr())
    assert A.gcd(D).degree()==0
    kc=list(map(int,K.all_coeffs()[::-1]))
    k=fmpz_mod_poly_ctx(41)(kc)
    assert k.degree()==13 and k.is_irreducible()
    F=fq_default_ctx(19,1,var="u",fq_type="FQ_NMOD")
    R=fq_default_poly_ctx(F); x=R.gen(); aa=F(3)
    K=R(kc)
    assert K(aa)==0 and K.derivative()(aa)!=0
    def sb(v):
        return R([sum(int(c)*aa**i for (i,),c in Poly(q,a).terms())
                  for q in Poly(v,b).all_coeffs()[::-1]])
    E0=sb(E)
    assert E0.degree()==3 and E0.gcd(sb(C[0])).gcd(sb(C[1]))==x-2
    J6,J7=R(cmp["J6"]),R(cmp["J7"])
    def scaled(v,s):return R([c*s**i for i,c in enumerate(v.coeffs())])
    G0=scaled(J7,aa)*J6-J7*scaled(J6,aa)
    G1=scaled(J7,F(2))*J6-J7*scaled(J6,F(2))
    assert G0.gcd(G1)==x and J6[0]!=0 and -J7[0]/J6[0]==F(12)
    print("Zero terminal pivot: exact two resultants, degree-13 irreducible at 41; at 19 a=3, b=2, r gcd r.")

def rational_identities(fdata,direct):
    F,a,b=field("a b",QQ); R,x=ring("x",F)
    def J(p,t=1):
        return sum(c*t**(i+1)/(i+1) for (i,),c in p.terms())
    def at(p,t):
        return sum(c*t**i for (i,),c in p.terms())
    def pp(poly):
        s,t=symbols("a b")
        return Poly(poly.as_expr(),s,t).primitive()[1].monic()
    P=x*(x-a); G=P*(x-b)
    n=[J(G*x**i) for i in range(4)]
    R0=n[1]*n[3]-n[2]**2-(n[0]*n[3]-n[1]*n[2])*x+(n[0]*n[2]-n[1]**2)*x*x
    ha,hb=[J(G*R0,t) for t in (a,b)]
    moments=[[J(G*x**i,t) for i in range(2)] for t in (a,b)]
    d=1-J(G**2)/at(G,1)**2
    nu=-a**3*b**3*(a-1)**2*(a-b)**3*(b-1)**2/720
    assert all(ha*moments[1][i]-hb*moments[0][i]==nu*(n[i+1]-d*n[i]) for i in range(2))
    z=hb/ha; L=nu*(x-d)/ha
    Z=at(P,b)
    B=(1-b+(J(L*P)-J(P,b)+z*J(P,a))/Z)/at(L,b)
    m=[n[i+1]-n[i] for i in range(3)]
    l0,l1=moments[0]
    D=m[0]*m[2]-m[1]**2
    QA0=(x-1)*((m[2]*l0-m[1]*l1)+x*(m[0]*l1-m[1]*l0))/D
    C=B*at(R0,b)-J(R0*P)/Z
    lam=((J(QA0*P)-J(P,a))/Z-B*at(QA0,b))/C
    Qa=QA0+lam*R0; Qb=z*Qa+L
    eta=B*(1-b)**2/2/C
    assert B*at(Qa,b)==(J(Qa*P)-J(P,a))/Z
    assert (1-b)-B*at(Qb,b)==(J(P,b)-J(Qb*P))/Z
    assert [J(G*G0*x**j) for G0 in (Qa,Qb) for j in range(2)]==moments[0]+moments[1]
    Rterm=eta*R0-(1-x)**2/2-(x-b)*B*L
    A,B0,C0=[Qa[(i,)] for i in (2,1,0)]
    D,E,F0=[Rterm[(i,)] for i in (2,1,0)]
    if direct:
        early=(A*F0)**2-2*A*C0*D*F0+(C0*D)**2-A*B0*E*F0+A*C0*E**2+B0**2*D*F0-B0*C0*D*E
    else:
        early=(A*F0-C0*D)**2-(A*E-B0*D)*(B0*F0-C0*E)
    P0=x*(x-b); z0=at(P0,a)
    e1=(J(P0,a)-J(Qa*P0))/z0
    e2=(J(P0,b)-J(Qb*P0))/z0
    K=(1-a)**2/2-(b-a)*B*at(Qb,a)-eta*at(R0,a)
    T=(b-a)*B*e2-eta*J(R0*P0)/z0
    late=at(Qa,a)*T*T+(e1+B*at(Qb,a)-(1-a))*T*K+B*e2*K*K
    p12,p9,p15=(sum(c*a**i*b**j for i,j,c in data[3]) for data in fdata)
    assert B.numer % ((a-1)**2*(b-1)).numer==0
    NB=B.numer//((a-1)**2*(b-1)).numer
    ee=(a**6*b**2*(a-b)**2*p12**2).numer
    ll=((a-1)**4*(b-1)**3*p9**2*p15).numer*NB
    assert pp(ee)==pp(early.numer) and pp(ll)==pp(late.numer)
    assert all(c==dict(((u,v),w) for u,v,w in fdata[2][3])[j,i] for i,j,c in fdata[2][3])
    print("Terminal-head affine factor and both physical column residual factorizations verified.")

def norm_witness(cmp,data,direct):
    p=397
    K=fmpz_mod_poly_ctx(p)
    assert K(cmp["J7"]).is_irreducible()
    F=fq_default_ctx(p,7,var="u",fq_type="FQ_NMOD")
    R=fq_default_poly_ctx(F)
    rt=cmp["split"](R,cmp["J7"],False)
    assert len(rt)==7 and all(rt)
    maxima=[]
    products=[1,1,1]
    for k,(degree,exponent,bounds,terms) in enumerate(data):
        assert degree==max(i+j for i,j,c in terms)
        assert bounds==[max(d[n] for d in [(i,j,degree-i-j) for i,j,c in terms]) for n in range(3)]
        maxima.append(30*(bounds[0]+bounds[1]+bounds[2]) if k<2 else 30*bounds[0]+15*bounds[2])
        for i,j,r in permutations(range(7),3):
            if k==2 and i>j:continue
            a,b,w=rt[i],rt[j],rt[r]
            if direct:
                val=sum(c*a**u*b**v*w**(degree-u-v) for u,v,c in terms)
            else:
                val=w**degree*sum(c*(a/w)**u*(b/w)**v for u,v,c in terms)
            assert val!=0
            products[k]*=val
    assert maxima==[720,540,435] and products==[F(23),F(33),F(11)]
    print("Norm degree caps [720, 540, 435]; 210/210/105 roles at theta=0 mod 397; nonzero products [23, 33, 11].")

if __name__=="__main__":
    assert argv[1:] in ([],["direct"])
    direct=bool(argv[1:])
    ns=source()
    fdata=loads((Path(__file__).resolve().parent/"factors.json").read_text())
    pivots(ns,direct)
    rational_identities(fdata,direct)
    norm_witness(ns,fdata,direct)
