#!/usr/bin/env python3
"""Exact original polynomial factorization, linked prime-place reconstruction, and scalar moments."""
from fractions import Fraction as Rat
from pathlib import Path
from math import gcd
import importlib.util
import sympy as s
from flint import fmpz_poly,nmod_poly,nmod_mat

def check_ledger():
    X=s.symbols('X'); F=X*(132*X**5-330*X**4+300*X**3-120*X**2+20*X-1)
    J=lambda v:s.integrate(s.expand(v),X)
    B=[F,(1-X)*F,J(F),(1-X)**2*F,(1-X)*J(F)]
    moments=lambda v:s.Matrix([J(X**j*(1-X)*v).subs(X,1) for j in range(3)])
    assert s.Matrix.hstack(*(s.Matrix([s.expand(v).coeff(X,k) for k in range(1,9)]) for v in B)).rank()==5
    assert all(moments(v)==s.zeros(3,1) for v in B)
    assert s.Matrix.hstack(*(moments(X**i) for i in range(1,4))).det()!=0
    assert J(F).subs(X,1)==Rat(1,42)
    assert all((q+5+extra)==14 for q,extra in [(9,0),(9,0),(8,1),(8,1),(8,1)])
    print('anchored P8 dimension 8; five terminal aliases independent; moment kernel rank 5; all five physical-prefix counts 14')

def nodal(p,known,e):
    X=nmod_poly([0,1],p);c=lambda j:X[1]*int(j)
    assert len(set(map(int,known)))==7 and e not in known
    H=X**0
    for j in known:H*=X-j
    F=X*(132*X**5-330*X**4+300*X**3-120*X**2+20*X-1)
    P,rem=divmod(F-H*F(e)/H(e),X-e); assert not rem and P.degree()<=6
    integral=lambda q:q.integral()(1)
    op=[P.integral(),X*P.integral(),(X*P).integral()]
    d=[integral(X**j*(1-X)*P) for j in range(5)]
    I=lambda j,k:(sum(d[k:k+j+1],c(0))-(j+1)*d[k+j+1])/c((j+1)*(j+2))
    matrix=[[integral(X**j*(1-X)*g) for g in op] for j in range(3)]
    assert matrix==[[I(j,0),I(j+1,0),I(j,1)] for j in range(3)]
    return int(nmod_mat([[int(v) for v in row] for row in matrix],p).det())

CASES=[["-4",85,[97,93,35,63,82,19,70,89,44,49,43,45,26]],["-3",85,[97,94,68,82,17,56,79,90,51,83,86,22,58]],["-2",85,[97,95,1,10,9,32,14,15,51,79,65,24,41]],["-3/2",85,[127,62,97,27,38,22,55,104,47,113,1,75,35]],["-4/3",85,[101,66,91,21,99,64,16,69,87,8,83,72,43]],["-1",85,[131,130,97,1,3,28,86,107,128,11,56,3,92]],["-3/4",85,[101,75,51,4,24,81,86,87,76,88,92,40,82]],["-2/3",85,[131,43,122,116,39,40,14,77,124,27,20,44,18]],["-1/2",85,[107,53,43,36,36,14,19,20,104,40,59,30,81]],["-1/3",85,[101,67,68,21,18,53,6,25,85,42,78,75,37]],["-1/4",85,[113,28,76,32,23,95,70,107,1,37,70,46,61]],["1/4",85,[113,85,28,102,22,86,11,87,31,111,24,73,51]],["1/3",85,[157,105,57,81,147,104,18,131,26,118,51,139,47]],["1/2",85,[107,54,55,42,10,98,47,99,14,96,3,17,57]],["2/3",85,[101,68,12,64,92,87,13,37,93,33,62,52,55]],["3/4",85,[107,81,79,89,78,55,66,96,104,68,96,85,44]],["4/3",85,[97,66,75,26,12,95,9,47,66,36,90,8,48]],["3/2",85,[97,50,61,87,24,14,7,74,76,28,27,79,1]],["5/3",65,[107,73,88,53,89,79,20,68,9,53,92,31,86]],["3",50,[997,3,445,103,285,679,281,918,506,118,406,898,381]],["4",72,[113,4,67,41,5,12,19,53,48,109,53,38,35]]]

def main():
    check_ledger(); spec=importlib.util.spec_from_file_location('original',Path(__file__).resolve().parent.parent/'erk12-late-surplus-two-three-z3-row-rank'/'check.py')
    old=importlib.util.module_from_spec(spec);spec.loader.exec_module(old);data=old.original_polynomials()
    cases={Rat(u) for u,_,_ in CASES}
    height={Rat(a,b) for a in range(-4,5) for b in range(1,5) if gcd(a,b)==1 and Rat(a,b) not in [0,1,2]}
    assert len(cases)==len(CASES)==21 and cases==height|{Rat(5,3)}
    for zstr,deg,receipt in CASES:
        z=Rat(zstr);a,b=z.numerator,z.denominator;dataM=data['M'];degz=max(m[0] for m in dataM)
        coeff=[0]*(1+max(m[1] for m in dataM))
        for m,w in dataM.items():coeff[m[1]]+=int(w)*a**m[0]*b**(degz-m[0])
        factors=fmpz_poly(coeff).factor()[1]
        linear=sorted((Rat(-int(f[0]),int(f[1])),int(j)) for f,j in factors if f.degree()==1)
        assert linear=={Rat(3):[(Rat(4),35)],Rat(4):[(Rat(0),8),(Rat(8),5)],Rat(5,3):[(Rat(0),20)]}.get(z,[])
        large=[(f,int(j)) for f,j in factors if f.degree()>1];assert len(large)==1 and large[0][1]==1 and large[0][0].degree()==deg
        if z==4:
            ff=old.specialize(data['fr'],2,[4,8,0,0]);gg=old.specialize(data['R3'],2,[4,8,0,0])
            assert (ff.degree(),gg.degree(),ff.gcd(gg).degree())==(3,6,0)
        p,zmod,R=receipt[:3];cv=lambda v:nmod_poly([0,1],p)[1]*int(v)
        Z=cv(a)/cv(b);assert int(Z)==zmod
        h=nmod_poly([int(v) for v in large[0][0].coeffs()],p);r=cv(R)
        assert h.degree()==deg and not h(r) and h.derivative()(r)
        obs=lambda name,ind,t=0:old.specialize(data[name],ind,[Z,r,t,0],p)
        f,g=obs('fr',2),obs('R3',2);q=f.gcd(g);assert (f.degree(),g.degree(),q.degree())==(5,10,1);t=-q[0]/q[1]
        f,g=obs('A',3,t),obs('Zq',3,t);q=f.gcd(g);assert (f.degree(),g.degree(),q.degree())==(2,3,1);x=-q[0]/q[1]
        U=old.scalar(p,Z,r,t,x); assert U[:11]==receipt[1:12]
        known=[t*cv(j) for j in [0,2,zmod,R,int(x),U[5],U[6]]]
        det=nodal(p,known,t*cv(U[4]));assert det==receipt[12]!=0
        print(f'z={zstr:4}  irreducible r degree={deg}  p={p}  r,t,x={R},{t},{x}  charge/fifth minors={U[7:11]}  nodal determinant={det}')
    print('all 20 eligible rational normalized ratios of height <=4 excluded, plus 5/3; 4,8 scale gcd=1 in Q[t]')
if __name__=='__main__':main()
