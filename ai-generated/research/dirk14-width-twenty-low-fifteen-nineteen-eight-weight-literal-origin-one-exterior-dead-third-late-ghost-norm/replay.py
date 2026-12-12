#!/usr/bin/env python3
"""Factored late-ghost identities and a nonzero ordered-triple clock norm."""
from hashlib import sha256
from math import lcm
from os import environ, pathsep
from pathlib import Path
import sys

from flint import fq_default_ctx, fq_default_poly_ctx, fmpz_mod_poly_ctx
from sympy import Matrix, Poly, expand, symbols
from sympy.polys.domains import QQ
from sympy.polys.fields import field

CMP = "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-comparison-norm"

def comparison():
    here = Path(__file__).resolve().parent
    pins = dict(line.split("\t") for line in (here/"PINNED.tsv").read_text().splitlines()[1:])
    roots = tuple(Path(p).resolve() for p in environ.get("RK_M5_INPUT_ROOTS", str(here.parent)).split(pathsep))
    dep = next(p/CMP for p in roots if (p/CMP/"SHA256SUMS").is_file() and
               sha256((p/CMP/"SHA256SUMS").read_bytes()).hexdigest() == pins[CMP])
    manifest = {name: digest for digest, name in
                (line.split(maxsplit=1) for line in (dep/"SHA256SUMS").read_text().splitlines())}
    data = (dep/"replay.py").read_bytes()
    assert sha256(data).hexdigest() == manifest["replay.py"]
    ns = {"__name__": "checked_comparison_norm"}
    exec(compile(data, CMP+"/replay.py", "exec"), ns)
    return ns

def guard(a,b):
    return (a**4*(1050*b**2-1260*b+315)
            +a**3*(-3360*b**2+4200*b-1120)
            +a**2*(3990*b**2-5220*b+1506)
            +a*(-2100*b**2+2880*b-900)
            +420*b**2-600*b+200)

def adjoint(a,b):
    return (a**3*(70*b**2-84*b+21)
            +a**2*(-105*b**3+56*b**2+63*b-28)
            +a*(126*b**3-147*b**2+20*b+10)
            -42*b**3+60*b**2-20*b)

def diagonal(a,b):
    return (a**4*(350*b**3-420*b**2+105*b)
            +a**3*(-840*b**3+945*b**2-140*b-42)
            +a**2*(840*b**3-960*b**2+126*b+60)
            +a*(-420*b**3+534*b**2-120*b-20)
            +84*b**3-120*b**2+40*b)

def k_poly(a,b,d):
    return (a**2*(420*b**2*d-280*b**2-700*b*d+525*b+315*d-252)
            +a*(-840*b**2*d+630*b**2+1470*b*d-1176*b-672*d+560)
            +420*b**2*d-336*b**2-756*b*d+630*b+350*d-300)

def convolution(u,v):
    return [sum(u[j]*v[k-j] for j in range(len(u)) if 0 <= k-j < len(v))
            for k in range(len(u)+len(v)-1)]

def direct_checks():
    K,a,b = field("a,b",QQ)
    def I(p,z=1,j=0):
        return sum(c*z**(i+j+1)/(i+j+1) for i,c in enumerate(p))
    def ev(p,z):
        return sum(c*z**i for i,c in enumerate(p))
    def det3(rows):
        (a,b,c),(d,e,f),(g,h,i)=rows
        return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
    P=[0,-a,1]
    G=convolution(P,[-b,1])
    d=1-I(convolution(G,G))/ev(G,1)**2
    N=[I(G,j=j) for j in range(4)]
    L=[[I(G,s,j) for j in range(2)] for s in (a,b)]
    assert L[0][0]*L[1][1]-L[0][1]*L[1][0] == a**3*b**3*(a-b)**3/120
    assert det3([[I(P,a,j),N[j],N[j+1]] for j in range(3)]) == -a**3*guard(a,b)/1512000
    m0,m1,m2=[N[j+1]-d*N[j] for j in range(3)]
    D=m0*m2-m1**2
    Q=[convolution([-d,1],[(m2*l0-m1*l1)/D,(m0*l1-m1*l0)/D]) for l0,l1 in L]
    u=(m2*N[0]-m1*N[1])/D
    v=(m0*N[1]-m1*N[0])/D
    R=[(1-d)**2*c/2 for c in [1+d*u,-u+d*v,-v]]
    assert I(convolution(R,G)) == I(convolution(R,G),j=1) == 0
    assert ev(R,d) == (1-d)**2/2
    qa,qb=[ev(q,b) for q in Q]
    B=(I(convolution(Q[0],P))-I(P,a))/(ev(P,b)*qa)
    delta=B*qb+(I(P,b)-I(convolution(Q[1],P)))/ev(P,b)
    t=25200*D*qa/(a**3*(b-d))
    assert delta*(2*t) == b*(a-b)*k_poly(a,b,d)
    assert -30*(a-1)**2*(b-1)**2*k_poly(a,b,d) == diagonal(a,b)
    predicted=B*ev(R,b)-I(convolution(R,P))/ev(P,b)
    actual=B*((1-b)*delta-(1-b)**2/2+(1-d)*(1-b-delta))
    assert actual-predicted == -adjoint(a,b)*delta**2/(210*b**3*(a-b)**3*(b-1)**2)

def symbolic_checks():
    x,a,b,z=symbols("x a b z")
    def J(f,c=1):
        return sum(t*c**(i+1)/(i+1) for (i,),t in Poly(f,x).terms())
    P=x*(x-a)
    G=P*(x-b)
    L=Matrix([[J(G*x**j,c) for j in range(2)] for c in (a,b)])
    assert expand(L.det()-a**3*b**3*(a-b)**3/120)==0
    N=[J(G*x**j) for j in range(4)]
    assert expand(Matrix([[J(P*x**j,a),N[j],N[j+1]] for j in range(3)]).det()
                  +a**3*guard(a,b)/1512000)==0
    m=[N[i+1]-z*N[i] for i in range(3)]
    M=Matrix([[m[0],m[1]],[m[1],m[2]]])
    DD=expand(M.det())
    Q=[expand((x-z)*((Matrix([[1,x]])*M.adjugate()*L.row(j).T)[0])) for j in range(2)]
    # The unnormalized orthogonal quadratic is the cross product of
    # the unshifted two moment rows. No rational x-dependent expressions.
    RR=expand(Matrix([[N[0],N[1],N[2]],[N[1],N[2],N[3]],[1,x,x*x]]).det())
    assert expand(RR.subs(x,z)-DD)==0
    RR=expand((1-z)**2*RR/2)
    assert expand(J(RR*G))==expand(J(RR*G*x))==0
    QA,QB=[expand(q.subs(x,b)) for q in Q]
    V=expand(J(Q[0]*P)-DD*J(P,a))
    W=expand(DD*J(P,b)-J(Q[1]*P))
    # Substitute d once in the exact integral and determinant numerators.
    L0,aa,bb=field("a,b",QQ)
    d=1-L0.from_expr(J(G**2))/L0.from_expr(G.subs(x,1)**2)
    def at(f):
        return sum(L0.from_expr(c)*d**k for (k,),c in Poly(f,z).terms())
    p=at(P.subs(x,b))
    dd,qa,qb,V,W=map(at,(DD,QA,QB,V,W))
    S0=p*qa
    dn=V*qb+W*qa
    k=at(k_poly(a,b,z))
    assert 50400*qa*dn == bb*(aa-bb)*k*aa**3*(bb-d)*dd*S0
    assert -30*(aa-1)**2*(bb-1)**2*k == diagonal(aa,bb)
    # Clear the first-live pivot and the moment determinant before the
    # final check. Actual B=V/S0 and delta=dn/(dd*S0).
    cc=(1-bb)**2/2+(bb-d)*(1-bb)
    cleared=dd*(V*((d-bb)*dn+cc*dd*S0-at(RR.subs(x,b))*S0)
                +at(J(RR*P))*p*qa**2)
    denom=210*bb**3*(aa-bb)**3*(bb-1)**2
    assert denom*cleared+adjoint(aa,bb)*dn**2==0

def norm_witness(ns,direct):
    af,bf=symbols("a b")
    triples=[(i,j,k) for i in range(7) for j in range(7)
             for k in range(7) if len({i,j,k})==3]
    assert len(triples)==210
    Fs=(guard,adjoint,diagonal)
    pol=[Poly(f(af,bf),af,bf) for f in Fs]
    degrees=[6,5,7]
    budgets=[]
    for P,D in zip(pol,degrees):
        exps=P.monoms()
        assert P.total_degree()==D
        budgets.append(tuple(max(v[i] for v in [(j,k,D-j-k) for j,k in exps]) for i in range(3)))
    assert budgets==[(4,2,6),(3,3,4),(4,3,6)]
    p,t=19,0
    assert ns["J7"][-1]%p!=0
    WW=[a+t*b for a,b in zip(ns["J7"],ns["J6"]+[0])]
    fac=fmpz_mod_poly_ctx(p)(WW).factor()[1]
    ds=sorted(q.degree() for q,e in fac)
    assert all(e==1 for q,e in fac)
    F=fq_default_ctx(p,lcm(*ds),var="z",fq_type="FQ_NMOD")
    R=fq_default_poly_ctx(F)
    roots=ns["split"](R,WW,False)
    assert all(r!=0 for r in roots)
    vals=[1,1,1]
    for i,j,k in triples:
        a,b,r=roots[i],roots[j],roots[k]
        if direct:
            terms=[sum(int(c)*a**u*b**v*r**(D-u-v) for (u,v),c in P.terms())
                   for P,D in zip(pol,degrees)]
        else:
            terms=[f(a/r,b/r)*r**D for f,D in zip(Fs,degrees)]
        assert all(w!=0 for w in terms)
        vals=[u*v for u,v in zip(vals,terms)]
    v0=[next(i for i in range(p) if x==i) for x in vals]
    print(f"p={p} theta={t}; split degrees {ds}; 210 ordered roles; norm values {v0}")

if __name__=="__main__":
    assert sys.argv[1:] in ([],["direct"])
    direct=bool(sys.argv[1:])
    (direct_checks if direct else symbolic_checks)()
    print("Exact row identities, guard determinant, and factored adjoint residual verified.")
    norm_witness(comparison(),direct)
    print("Product degree at most 1050; the candidate polynomial is nonzero.")
