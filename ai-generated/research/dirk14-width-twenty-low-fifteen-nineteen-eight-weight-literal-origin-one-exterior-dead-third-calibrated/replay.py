#!/usr/bin/env python3
"""Exact dead-third head identity, fourth quartic, and two zero-pivot fields."""
from hashlib import sha256
from os import environ, pathsep
from pathlib import Path
import sys

from flint import fq_default_ctx, fq_default_poly_ctx, fmpz_mod_poly_ctx
from sympy import Matrix, Poly, expand, resultant, symbols
from sympy.polys.domains import QQ
from sympy.polys.fields import field
from sympy.polys.rings import ring

BASE="dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-"
PARENT=BASE+"one-exterior-dead-third-late-ghost-norm"
CMP=BASE+"comparison-norm"

def source(packet):
    here=Path(__file__).resolve().parent
    pins=dict(line.split("\t") for line in (here/"PINNED.tsv").read_text().splitlines()[1:])
    roots=tuple(Path(r).resolve() for r in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep))
    dep=next(r/packet for r in roots if (r/packet/"SHA256SUMS").is_file() and
             sha256((r/packet/"SHA256SUMS").read_bytes()).hexdigest()==pins[packet])
    manifest=dict((name,digest) for digest,name in
                  (line.split(maxsplit=1) for line in (dep/"SHA256SUMS").read_text().splitlines()))
    payload=(dep/"replay.py").read_bytes()
    assert sha256(payload).hexdigest()==manifest["replay.py"]
    ns={"__name__":"checked_parent"}
    exec(compile(payload,packet+"/replay.py","exec"),ns)
    return ns

def head_and_quartic(prev,direct):
    F,a,b=field("a,b",QQ)
    R,x=ring("x",F)
    def J(p,y=1):
        return sum(c*y**(j+1)/(j+1) for (j,),c in p.terms())
    def at(p,t):
        return sum(c*t**j for (j,),c in p.terms())
    G=x*(x-a)*(x-b)
    n=[J(x**i*G) for i in range(4)]
    R0=n[1]*n[3]-n[2]**2-(n[0]*n[3]-n[1]*n[2])*x+(n[0]*n[2]-n[1]**2)*x*x
    assert J(G*R0)==J(x*G*R0)==0
    m=[n[j+1]-n[j] for j in range(3)]
    assert at(R0,1)==m[0]*m[2]-m[1]**2
    ha,hb=[J(G*R0,y) for y in (a,b)]
    for h,s,t in [(ha,a,b),(hb,b,a)]:
        assert h == -s**3*(s-1)**2*prev["adjoint"](s,t)/151200
    Z=x*x*(x-1)**2
    Ia=[]
    for s,t,h in [(a,b,ha),(b,a,hb)]:
        V=Z*(x-t)**2
        v=at(V,s)
        Ia.append((h/v)*V*(1-(at(V.diff(x),s)/v)*(x-s)))
    B=Z*(x-a)*(x-b)
    I0=B*(((b-x)*(-ha/at(B.diff(x),a)))+((x-a)*(-hb/at(B.diff(x),b))))/(b-a)
    I=(Ia[0],Ia[1])
    q=(I[0].diff(x),I[1].diff(x))
    U=((b-x)/(b-a),(x-a)/(b-a))
    for t in (0,1,a,b):
        assert all(at(v,t)==0 for v in q)
        assert at(I0,t)==0
    for s,i in [(a,0),(b,1)]:
        assert at(I[i],s)==[ha,hb][i] and at(I[1-i],s)==0
        assert at(I0.diff(x),s)==-[ha,hb][i]
    assert at(I0.diff(x),0)==at(I0.diff(x),1)==0
    assert all(at(p,0)==at(p,1)==0 for p in I)
    def wedge(v,w):
        return v[0]*w[1]-v[1]*w[0]
    D=wedge(q,U); X=wedge(I,U); N=wedge(q,I)
    A=X*(I0.diff(x)*D+N)-I0*D**2
    assert A.degree()<=20
    if direct:
        for t,k in ((0,5),(1,5),(a,3),(b,3)):
            q0=A
            for _ in range(k):
                assert at(q0,t)==0
                q0=q0.diff(x)
    else:
        divisor=x**5*(x-1)**5*(x-a)**3*(x-b)**3
        assert A.exquo(divisor).degree()<=4
    print("Both calibrated head evaluations and all fourth-quartic multiplicities verified.")

def elimination(prev,direct):
    x,a,b=symbols("x a b")
    def J(p,y=1):
        return sum(c*y**(i+1)/(i+1) for (i,),c in Poly(p,x).terms())
    G=x*(x-a)*(x-b)
    E=expand(210*((1-b)*G.subs(x,1)**2-J(G**2)))
    h=expand(210*G.subs(x,1)**2)
    d=expand(h-210*J(G**2))
    N=[J(G*x**j) for j in range(4)]
    m=[h*N[i+1]-d*N[i] for i in range(3)]
    L=[J(G*x**i,a) for i in range(2)]
    T=expand(-3600*expand((m[2]-b*m[1])*L[0]+(b*m[0]-m[1])*L[1])/a**3)
    H=prev["guard"](a,b)
    assert all(c.is_Integer for P in (H,E,T) for c in Poly(P,a,b).coeffs())

    def res(A,B):
        if not direct:
            return expand(resultant(A,B,b))
        left,right=Poly(A,b).all_coeffs(),Poly(B,b).all_coeffs()
        m,n=len(left)-1,len(right)-1
        syl=[([0]*i+left+[0]*(n-1-i)) for i in range(n)]
        syl+=([0]*i+right+[0]*(m-1-i) for i in range(m))
        return expand(Matrix(syl).det(method="berkowitz"))

    C1=Poly.from_list([583443000,-6093738000,29172878875,-84938856450,
        168232398250,-240094766800,254974563060,-204984852520,125548315720,
        -58382483136,20319801952,-5140032000,894528000,-96000000,4800000],a)
    C2=Poly.from_list([33339600,-380812320,2014029360,-6542887680,
        14599746847,-23691455256,28852659612,-26803595032,19092398268,
        -10378315920,4238044528,-1260748800,258316800,-32640000,1920000],a)
    assert res(H,E)==expand(-210*(a-1)**2*C1.as_expr())
    J3=35*a**3-60*a**2+30*a-4
    assert res(H,T)==expand(175*a**4*J3**2*C2.as_expr())
    def coeff(p):
        return list(map(int,p.all_coeffs()[::-1]))
    def pattern(c,p):
        K=fmpz_mod_poly_ctx(p)
        q=K(c)
        assert q.degree()==14 and q.gcd(q.derivative()).degree()==0
        return sorted(f.degree() for f,e in q.factor()[1] if e==1)
    assert pattern(coeff(C1),17)==[1,13]
    assert pattern(coeff(C1),31)==[6,8]
    assert pattern(coeff(C2),31)==[14]
    print("Zero pivot: exact split resultants; degree-14 factors irreducible by mod 17/31.")
    return a,b,H,E,T,C1,C2

def local(pieces,cmp,direct):
    a,b,H,E,T,C1,C2=pieces
    K=fmpz_mod_poly_ctx(19)
    F2=fq_default_ctx(modulus=K([15,9,1]),var="u",fq_type="FQ_NMOD")
    F1=fq_default_ctx(19,1,var="u",fq_type="FQ_NMOD")
    for i,c,s,X,FF in [(1,C1,F2.gen(),E,F2),(2,C2,F1(11),T,F1)]:
        R=fq_default_poly_ctx(FF)
        v=R.gen()
        def gcd(f,g):
            if not direct:
                return f.gcd(g)
            while not g.is_zero(): f,g=g,f%g
            return f/f.leading_coefficient()
        def specialize(P):
            return R([sum(int(v)*s**j for (j,),v in Poly(q,a).terms())
                      for q in Poly(P,b).all_coeffs()[::-1]])
        p=R(list(map(int,c.all_coeffs()[::-1])))
        assert p(s)==0 and p.derivative()(s)!=0
        h,l=specialize(H),specialize(X)
        assert h.degree()==2
        gg=gcd(h,l)
        assert gg.degree()==1
        w=-gg[0]/gg[1]
        target=15*s+12 if i==1 else FF(8)
        assert w==target and s not in (0,1) and w not in (0,1,s)
        J6,J7=R(cmp["J6"]),R(cmp["J7"])
        def compose(k,t):
            return R([coef*t**j for j,coef in enumerate(k.coeffs())])
        aa=compose(J7,s)*J6-J7*compose(J6,s)
        bb=compose(J7,w)*J6-J7*compose(J6,w)
        assert gcd(aa,bb)==v
        assert J6[0]!=0 and -J7[0]/J6[0]==FF(8)/7 and J7.leading_coefficient()!=0
        print(f"p=19 branch {i}: a={s}, b={w}; unit H lead; only r=0 in the specialized gcd.")
    print("No zero-pivot branch survives; only the degree-at-most-390 S norm is needed.")

if __name__=="__main__":
    assert sys.argv[1:] in ([],["direct"])
    direct=bool(sys.argv[1:])
    prev,cmp=source(PARENT),source(CMP)
    head_and_quartic(prev,direct)
    local(elimination(prev,direct),cmp,direct)
