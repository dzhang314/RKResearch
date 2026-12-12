#!/usr/bin/env python3
"""Single good-fiber diagnostic for the two original-diagonal cubics."""
from collections import Counter
from hashlib import sha256
from itertools import combinations
from os import environ, pathsep
from pathlib import Path
from sys import argv

from flint import fq_default_ctx, fq_default_poly_ctx, fmpz_mod_poly_ctx


CMP = "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-comparison-norm"
P = 19


def load_comparison():
    here = Path(__file__).resolve().parent
    pins = dict(row.split("\t") for row in (here/"PINNED.tsv").read_text().splitlines()[1:])
    roots = tuple(Path(r).resolve() for r in
                  environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep))
    folder = next(r/CMP for r in roots if (r/CMP/"SHA256SUMS").is_file() and
                  sha256((r/CMP/"SHA256SUMS").read_bytes()).hexdigest()==pins[CMP])
    entries = {n:h for h,n in (l.split(maxsplit=1) for l in
                               (folder/"SHA256SUMS").read_text().splitlines())}
    src = (folder/"replay.py").read_bytes()
    assert sha256(src).hexdigest()==entries["replay.py"]
    scope = {"__name__":"checked_comparison","__file__":str(folder/"replay.py")}
    exec(compile(src,str(folder/"replay.py"),"exec"),scope)
    return scope


def integrate(cs):
    return sum(c*pow(i+1,-1,P) for i,c in enumerate(cs))


def multiplied(a,b):
    c = [0]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b):
            c[i+j] += u*v
    return c


def homogeneous(R,early,r):
    u = early[2]
    D = R.gen()
    momega, mzeta, ss = [], [], []
    for i,a in enumerate(early):
        v,w = [t for j,t in enumerate(early) if i!=j]
        pr = (r-v)*(r-w)
        e = 2*pr+2*r*((r-v)+(r-w))
        first = (a-v)*(a-w)
        second = 2*((a-v)+(a-w))
        l = (3*a-2*r)*first-a*(r-a)*second
        bb = 2*first+a*second
        z = D*(-e)+r*pr
        s = z*(r-a)-D*(r*pr)
        o = z*l+D*(r*pr*bb)
        momega.append(o)
        mzeta.append(s*a)
        ss.append(s)
    marked = sum(mzeta[i]*momega[(i+1)%3]*momega[(i+2)%3] for i in range(3))
    a,b = early[:2]
    vals = [-(a*b*u)*pow(i+2,-1,P)
            +(a*b+a*u+b*u)*r*pow(i+3,-1,P)
            -(a+b+u)*r*r*pow(i+4,-1,P)
            +r**3*pow(i+5,-1,P) for i in range(3)]
    a0,a1,a2 = vals
    l0,l1 = a2-a1,a0-a1
    tau_r = (r-a)*(r-b)*(r-u)
    d = D*(-tau_r*(l0+l1))+r*(a0*a2-a1*a1)
    lc = r*l0+u*l1
    sc = integrate(multiplied(multiplied([l0,l1],[0,-1,1]),[a*b,-r*(a+b),r*r]))
    firstadj = ss[2]*d*(D+u-r)*r + D**2*ss[2]*(tau_r*lc)
    firstadj += D**2*(r**3*u*(u-a)*(u-b)*sc)
    guard = D*d*ss[2]*momega[0]*momega[1]*momega[2]
    return marked,firstadj,guard


def normalized(R,early,r):
    a,b,c = ns = [x/r for x in early]
    D = R.gen()
    delta = D*(1/r)
    omegas,zetas,weights = [],[],[]
    scale = r-r+1
    for i,s in enumerate(ns):
        v,w = [t for j,t in enumerate(ns) if i!=j]
        den = s*s*(s-v)**2*(s-w)**2
        eta = (1-v)**2*(1-w)**2/den
        lup = 2/s+2/(s-v)+2/(s-w)
        lep = 2+2/(1-v)+2/(1-w)
        A = 1-(1-s)*lup
        omegas.append((1-delta*lep)*(eta*A)+delta*(eta*lup))
        zetas.append((1-delta*lep)*(eta*(1-s))-delta*eta)
        weights.append((s-v)*(s-w))
        # omega_i/V_i(D) in original time units.
        o = early[i]
        v,w = [t for j,t in enumerate(early) if i!=j]
        scale *= r*(r-v)*(r-w)/(o**3*((o-v)*(o-w))**3)
    marked = sum(zetas[i]*omegas[(i+1)%3]*omegas[(i+2)%3]*(1/weights[i])
                 for i in range(3))
    G = multiplied(multiplied([0,1],[-a,1]),multiplied([-b,1],[-c,1]))
    A0,A1,A2 = [integrate([0]*i+G) for i in range(3)]
    at1 = sum(G)
    B0,B1,B2 = [R([t])-delta*at1 for t in (A0,A1,A2)]
    delta_mat = B0*B2-B1*B1
    l0,l1 = A2-A1,A0-A1
    pc = multiplied(multiplied([0,1],[-a,1]),multiplied([-b,1],[-1,1]))
    den_pc = c*(c-a)*(c-b)*(c-1)
    Sc = integrate(multiplied([l0,l1],pc))/den_pc
    z = zetas[2]
    firstadj = z*delta_mat*(delta+c-1)+delta**2*at1*(z*(l0+l1*c)-Sc)
    u = early[2]
    v,w = early[:2]
    adj_scale = (r-v)*(r-w)/(r**9*u*u*((u-v)*(u-w))**2)
    guard_scale = adj_scale * r * scale
    return (marked,firstadj,delta*delta_mat*z*omegas[0]*omegas[1]*omegas[2],
            r*scale,adj_scale,guard_scale)


def sylvester(f,g,F):
    a = [f[i] for i in range(3,-1,-1)]
    b = [g[i] for i in range(3,-1,-1)]
    z = F(0)
    A = [[z]*i+a+[z]*(2-i) for i in range(3)]
    A += [[z]*i+b+[z]*(2-i) for i in range(3)]
    det = F(1)
    for k in range(6):
        j = next((i for i in range(k,6) if A[i][k]!=0),None)
        if j is None:
            return z
        if j!=k:
            A[k],A[j] = A[j],A[k]
            det = -det
        e = A[k][k]
        det *= e
        for i in range(k+1,6):
            c = A[i][k]/e
            for j in range(k+1,6):
                A[i][j] -= c*A[k][j]
            A[i][k] = z
    return det


def run(direct):
    comp = load_comparison()
    b = fmpz_mod_poly_ctx(P)
    W = b(comp["J7"])  # theta=0
    assert W.degree()==7 and W[0]!=0 and W.gcd(W.derivative()).degree()==0
    sf = W.factor()[1]
    assert sorted((f.degree(),e) for f,e in sf)==[(1,1),(3,1),(3,1)]
    F = fq_default_ctx(P,3,var="u",fq_type="FQ_NMOD")
    R = fq_default_poly_ctx(F)
    hull_roots = comp["split"](R,comp["J7"],False)
    assert len(hull_roots)==7 and all(r!=0 for r in hull_roots)
    labels = sorted(hull_roots,key=lambda x:tuple(map(int,x.to_list())))
    census, infeasible = Counter(), []
    count = 0
    for i,r in enumerate(labels):
        for j,u in enumerate(labels):
            if i==j:
                continue
            for a,b_ in combinations([s for k,s in enumerate(labels) if k not in (i,j)],2):
                t = (a,b_,u)
                f,g,guards = homogeneous(R,t,r)
                if direct:
                    f1,g1,guards1,m_scale,f_scale,guard_scale = normalized(R,t,r)
                    assert m_scale!=0 and f_scale!=0 and guard_scale!=0
                    assert f1==f*m_scale and g1==g*f_scale
                    assert guards1==guards*guard_scale
                    f,g,guards = f1,g1,guards1
                assert max(f.degree(),g.degree())<=3
                gcd = f.gcd(g)
                pole = f[3]==0 and g[3]==0
                raw_ok = gcd.degree()==0 and not pole
                if not direct:
                    assert (sylvester(f,g,F)!=0)==raw_ok
                only_guard = None
                if gcd.degree()>0 and not guards.is_zero():
                    only_guard = (gcd//gcd.gcd(guards**3)).degree()==0
                summary = (f.degree(),g.degree(),gcd.degree(),pole,only_guard,guards.is_zero())
                census[summary] += 1
                if not raw_ok:
                    coords = tuple(tuple(map(int,s.to_list())) for s in (r,u,a,b_))
                    infeasible.append((coords,summary))
                count += 1
    assert count==420
    print("p=19 theta=0; hull factor degrees 1,3,3; 420 fixed residue roles")
    print("census columns: deg M, deg F, deg finite gcd, common infinity, only guard roots, zero guard")
    for summary,n in sorted(census.items(),key=lambda kv:str(kv[0])):
        print(summary,n)
    print(f"padded nonzero roles {count-len(infeasible)}; raw resultant zero roles {len(infeasible)}")
    if infeasible:
        print("failure census sha256",sha256(repr(infeasible).encode()).hexdigest())
        for role in infeasible[:8]:
            print("first failing role (r,u,a,b), census:",role)
        print("No global nonvanishing conclusion from this raw specialization.")
    else:
        print("Every raw padded Sylvester determinant nonzero; this is a nonzero norm witness only.")


if __name__=="__main__":
    assert argv[1:] in ([],["direct"])
    run(bool(argv[1:]))
