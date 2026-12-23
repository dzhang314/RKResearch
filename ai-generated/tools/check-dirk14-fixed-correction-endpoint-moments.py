"""Exact finite models for the eight fixed-correction endpoint moments.

msolve constructs a rational univariate candidate.  The checker verifies
the candidate over QQ, checks simplicity and irreducibility, and rejects
the one number field by a good residue.  Completeness follows from the
degree-70 Segre hyperplane-section argument in the accompanying proof,
not from any unverified solver output.
"""
import ast
import math
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import tempfile

import sympy as sp
from flint import fmpz_poly, nmod_mat, nmod_poly

m=runpy.run_path(str(Path(__file__).with_name("check-dirk14-fixed-label-primitives.py")))


def endpoint_moments():
    """Bilinear in the normalized forward and opposite coefficients."""
    X=m["X"];z,a,b,c,d,h0,h1,h2,h3=sp.symbols("z a b c d h0 h1 h2 h3")
    F=X**2+a*X**3+b*X**4+c*X**5+d*X**6;G=sp.diff(F,X)
    h4=1-h0-h1-h2-h3
    H=(X-1)*(h0+h1*X+h2*X**2+h3*X**3+h4*X**4)
    I=lambda P:m["primitive"](sp.expand(P)).subs(X,1)
    K=I(H)-m["primitive"](H)
    eq=[I(F*V) for V in (H,X*H,K,X**2*H,X*K,m["primitive"](X*H).subs(X,1)-m["primitive"](X*H))]
    eq.extend([I(sp.cancel(F*H/(X-1)))-F.subs(X,1)/56,
               I(sp.cancel(K*G/X))-K.subs(X,0)/28])
    return (z,a,b,c,d,h0,h1,h2,h3),eq,z*d*F.subs(X,1)*h4-1


def candidate(vs,eq,guard):
    msolve=os.getenv("RK_MSOLVE") or shutil.which("msolve")
    assert msolve,"Set RK_MSOLVE to the msolve executable."
    polys=[str(sp.Poly(f,*vs,domain=sp.QQ).clear_denoms()[1].as_expr()).replace("**","^")
           for f in eq+[guard]]
    inp=",".join(map(str,vs))+"\n0\n"+",\n".join(polys)
    with tempfile.TemporaryDirectory() as td:
        input_path=Path(td)/"input";output_path=Path(td)/"output"
        input_path.write_text(inp)
        subprocess.run([msolve,"-f",str(input_path),"-o",str(output_path),"-t","4","-P","1"],
                       check=True,capture_output=True,text=True)
        # The exact rational-parametrization portion of msolve 0.7.5
        # precedes its real-root isolation intervals.  The latter are
        # not used.  Verify all reconstructed polynomials below.
        lines=output_path.read_text().splitlines()
    assert int(lines[2].strip().rstrip(","))==70
    assert ast.literal_eval(lines[3].strip().rstrip(","))==list(map(str,vs))
    assert ast.literal_eval(lines[4].strip().rstrip(","))==[0]*8+[1]
    P=fmpz_poly(ast.literal_eval(lines[6].strip()[1:].rstrip(","))[1])
    D=fmpz_poly(ast.literal_eval(lines[7].strip().rstrip(","))[1])
    params=[]
    for i in range(9,25,2):
        A,b=ast.literal_eval(lines[i]+lines[i+1].rstrip(","))
        params.append((fmpz_poly(A[1]),int(b)))
    return P,D,params


def check():
    vs,eq,guard=endpoint_moments()
    P,D,R=candidate(vs,eq,guard)
    assert P.degree()==70 and D==P.derivative() and P.gcd(D).degree()==0
    assert [(f.degree(),e) for f,e in P.factor()[1]]==[(70,1)]
    # Coordinates are -R_i/(c_i P'); the last coordinate is the
    # primitive element itself.  Clear denominators for exact replay.
    C=math.lcm(*(b for A,b in R));den=C*D
    nums=[-A*(C//b) for A,b in R]+[den*fmpz_poly([0,1])]
    for i,f in enumerate(eq+[guard]):
        poly=sp.Poly(f,*vs,domain=sp.QQ).clear_denoms()[1];degree=poly.total_degree()
        ans=fmpz_poly()
        for ex,coeff in poly.terms():
            v=fmpz_poly([int(coeff)])*den**(degree-sum(ex))
            for a,k in zip(nums,ex):
                if k:v*=a**k
            ans+=v
        assert not ans%P
    print("Degree-70 irreducible exact univariate model; eight moments and guard verified.")
    # Simplicity of every model: one good residue suffices by
    # irreducibility, and gives 70 distinct isolated points in the
    # Segre product of the two coefficient projective spaces.
    p=1009;root=966
    def mod(A):return nmod_poly(list(map(int,A)),p)
    assert mod(P).degree()==70 and not mod(P)(root) and mod(D)(root)
    den0=int(mod(den)(root));assert den0
    vals=[int(mod(a)(root))*pow(den0,-1,p)%p for a in nums]
    assert vals==[432,1000,629,51,243,737,943,605,966]
    def red(c):
        c=sp.Rational(c);return int(c.p)*pow(int(c.q),-1,p)%p
    def ev(f):
        out=0
        for ex,c in sp.Poly(f,*vs,domain=sp.QQ).terms():
            v=red(c)
            for a,k in zip(vals,ex):v=v*pow(a,k,p)%p
            out=(out+v)%p
        return out
    derivative=nmod_mat([[ev(sp.diff(f,v)) for v in vs[1:]] for f in eq],p)
    assert derivative.rank()==8
    print(f"Simple Segre points: Jacobian rank 8/8 at ({p},{root}).")
    # One residue also suffices to reject the unique field. Recover the
    # canonical center polynomial from the signed Gaussian moments.
    _,a,b,c,d,h0,h1,h2,h3=vals;X=nmod_poly([0,1],p)
    F=nmod_poly([0,0,1,a,b,c,d],p);G=F.derivative()
    H=(X-1)*nmod_poly([h0,h1,h2,h3,(1-h0-h1-h2-h3)%p],p)
    def integ(P):return sum(int(P[i])*pow(i+1,-1,p) for i in range(P.degree()+1))%p
    def primitive(P):return nmod_poly([0]+[int(P[i])*pow(i+1,-1,p)%p for i in range(P.degree()+1)],p)
    K=int(primitive(H)(1))-primitive(H)
    mm=[integ(X**j*G*H) for j in range(4)]
    B=nmod_mat([[-mm[1],mm[0]],[-mm[2],mm[1]]],p);assert B.rank()==2
    uv=B.solve(nmod_mat([[-mm[2]],[-mm[3]]],p))
    center=X**2-int(uv[0,0])*X+int(uv[1,0])
    D5,D6=[sp.Poly(sp.jacobi(n,1,1,2*m["X"]-1),m["X"]).monic() for n in (5,6)]
    D5,D6=[nmod_poly([red(P.nth(i)) for i in range(P.degree()+1)],p) for P in (D5,D6)]
    R=F-int(F(1))*pow(int(D6(1)),-1,p)*D6
    T=K-int(K(0))*pow(int(D6(0)),-1,p)*D6
    assert m["proper_scalar_fixed_hull_rank_mod"]([R*T,-center*G*H],D5,D6,center,p)==2
    print("Fixed-correction model: canonical center",center,"full Jacobi hull rank 2/2.")
    print("The degree-70 Segre section exhausts the normalized models; fixed corrections excluded.")


if __name__=="__main__":
    check()
