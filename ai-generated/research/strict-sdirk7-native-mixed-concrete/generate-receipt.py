#!/usr/bin/env python3
"""Independent exact generation of the finite mixed-anchor inverse directory."""
from fractions import Fraction
from functools import reduce
from itertools import combinations
from math import factorial
from pathlib import Path
import argparse, ast, re
import sympy as s

ROOT = Path(__file__).resolve().parent
PROJ = 'strict-sdirk7-native-mixed-projection/SDIRKSevenMixedProjection.lean'
x,z,v = s.symbols('x z v')

def int_list(poly,var):
    p=s.Poly(poly,var,domain=s.ZZ)
    return [int(p.nth(i)) for i in range(p.degree()+1)]

def moments(centre_h, stride_h, shift):
    return s.expand(sum(a*b*s.Rational(factorial(i+shift)*factorial(j),factorial(i+j+shift+1))*z**(i+j)
             for i,a in enumerate(centre_h) for j,b in enumerate(stride_h)))

def advance(h):
    a,b,c=h
    return [-a,a-b,b/2-c,c/3]

def scalar_data(proj):
    fstr=re.search(r'def mixedFactor30Coeffs : List ℤ :=\s*(\[[^\]]*\])',proj.read_text(),re.S)
    assert fstr is not None
    F=ast.literal_eval(fstr.group(1))
    assert len(F)==31 and F[-1]==11
    low=[-a*11**(29-j) for j,a in enumerate(F[:-1])]
    Z=[s.Integer(1),s.Integer(-2),s.Rational(1,2)]
    A=[v*v*(v-1),-v*(v-2)*(2*v-1),(v-2)*(v-1)**2/2]
    q=s.Poly(5040*moments(advance(Z),advance(A),0),v)
    qs=[q.nth(i) for i in range(4)]
    Gram=s.Matrix([[6300,12600,1260,105],[12600,24480,2340,180],
                   [1260,2340,210,15],[105,180,15,1]])
    H=s.Matrix([-2,z/2,-z*z,z**3])
    J=s.Matrix([-v*v*(2*v-1),z*v*(v-1)**2/2,
                -z*z*(v-2)*(v-1)*(2*v-1)/2,z**3*(v-2)*(2*v*v-6*v+3)/2])
    g=s.Poly(2*(H.T*Gram*J)[0],v)
    gs=[g.nth(i) for i in range(4)]
    wd=lambda i,j:qs[i]*gs[j]-qs[j]*gs[i]
    den=s.expand((wd(3,0)+wd(2,1))*wd(3,2)-wd(3,1)**2)
    num=s.expand(wd(3,1)*wd(3,0)-wd(3,2)*wd(2,0))
    scalars=[]
    for f,scale in [(moments(Z,advance(A),0),720),(moments(Z,advance(A),1),5040),
                    (moments(advance(Z),A,1),5040)]:
        f=s.Poly(scale*f,v)
        scalars.append((scale,[int_list(f.nth(i),z) for i in range(4)]))
    return F,low,int_list(den,z),int_list(num,z),scalars

def finite(data, prime):
    F,low,den,num,scalars=data
    m=s.Poly(x**30-sum(a*x**i for i,a in enumerate(low)),x,modulus=prime)
    assert m.degree()==30
    orig=s.Poly(sum(a*(x*pow(11,-1,prime))**i for i,a in enumerate(F)),x,modulus=prime).monic()
    assert m==orig
    tab={}
    def I(k): return s.Poly(k,x,modulus=prime)
    zero,one=I(0),I(1)
    def read(u): return tuple(int(u.nth(i))%prime for i in range(30))
    def mul(a,b): return (a*b).rem(m)
    def inv(a):
        k=read(a)
        if k not in tab:
            assert s.gcd(a,m).degree()==0,('nonunit',prime,k)
            u=s.invert(a,m).rem(m)
            assert mul(a,u)==one
            tab[k]=u
        return tab[k]
    def div(a,b): return mul(a,inv(b))
    def horner(x,xs):
        return reduce(lambda t,c:c+mul(x,t),reversed(xs),zero)
    def int_horner(x,xs):
        return horner(x,list(map(I,xs)))
    def prod(xs): return reduce(mul,xs,one)
    def poly_prod(a,b):
        r=[zero]*(len(a)+len(b)-1)
        for i,ai in enumerate(a):
            for j,bj in enumerate(b):
                r[i+j]+=mul(ai,bj)
        return r
    def nodal(xs): return reduce(lambda p,u:poly_prod(p,[-u,one]),xs,[one])
    r0=s.Poly(x,x,modulus=prime)
    w=div(r0,I(11))
    t=div(int_horner(w,num),int_horner(w,den))
    T,L,M=[div(horner(t,[int_horner(w,row) for row in rows]),I(scale))
            for scale,rows in scalars]
    a,c=div(mul(w,L),T),div(mul(w,M),T)
    r=[w-one-mul(I(i),t) for i in [2,1,0]]
    for j,k in combinations([one,a,c,*r],2):
        assert s.gcd(j-k,m).degree()==0
    H=[prod([t,t,t-one]),-prod([t,t-I(2),mul(I(2),t)-one]),div(prod([t-I(2),t-one,t-one]),I(2))]
    G=[-H[0],H[0]-H[1],div(H[1],I(2))-H[2],div(H[2],I(3))]
    ec1=-horner(one,G)
    ec2=div(-horner(one+t,G),one+mul(I(2),t)-mul(t,t))
    ec=ec1+mul(div(ec2-ec1,t),w-c-one)
    gc=horner(w-c,G)
    k=[div(horner(w-u,H),horner(one,H)) for u in r]
    def mean(coefs):
        power=one
        ss=zero
        for j,b in enumerate(coefs):
            ss+=mul(b,div(power,I(j+1)))
            power=mul(w,power)
        return ss
    fixed=[one,a,c,*r]
    V=[mean(nodal(fixed[:i]+fixed[i+1:])) for i in (2,3,4,5)]
    P2=[I(2),I(-4),one]
    U=[prod([k[i],r[i]-one,mean(poly_prod(P2,nodal([a,c]+r[:i]+r[i+1:])))]) for i in range(3)]
    def Ec(samples):
        return sum([div(mul(samp,prod(c-r[j] for j in range(3) if i!=j)),
                        prod(r[i]-r[j] for j in range(3) if i!=j)) for i,samp in enumerate(samples)],zero)
    alpha=mul(ec,Ec(k))+gc
    beta0=mul(ec,Ec([mul(ki,vi) for ki,vi in zip(k,V[1:])]))+mul(gc,V[0])
    eta=div(-beta0,alpha)
    vr=[mul(ki,vi+eta) for ki,vi in zip(k,V[1:])]
    B,D=mean(nodal(fixed[1:])),mean(nodal(fixed))
    fr=[B+mul(D,u-one)-mul(eta,horner(u,P2)) for u in r]
    d=mul(U[0],mul(vr[1],fr[2])-mul(vr[2],fr[1]))-mul(U[1],mul(vr[0],fr[2])-mul(vr[2],fr[0]))+mul(U[2],mul(vr[0],fr[1])-mul(vr[1],fr[0]))
    for a in [T,alpha,d]: inv(a)
    print('mod',prime,'power basis degrees:', [f.degree() for f,n in m.factor_list()[1]],'inverse records:',len(tab))
    print('T, alpha, determinant residues:',[list(read(u)) for u in (T,alpha,d)])
    return [list(read(u)) for u in (T,alpha,d)],[(list(k),list(read(u))) for k,u in tab.items()]

def make_lean(data, tab):
    F,low,den,num,scalars=data
    invtext=',\n   '.join(f'({a}, {b})' for a,b in tab)
    rows='\n\n'.join(f'def center{name}Coeffs : List (List Int) :=\n  {vs}' for name,(_,vs) in zip('TLM',scalars))
    return f'''module
public import SDIRKSevenResidueCompute

@[expose] public section

/-! # Exact literal residue fixture (reproducible with generate-receipt.py) -/
namespace RKResearch.Certified.MixedResidue

def originalMixedCoeffs : List Int :=
  {F}

def monicLow : List Int :=
  {low}

def spacingDen : List Int :=
  {den}

def spacingNum : List Int :=
  {num}

{rows}

def inverseDirectory : List (Vec × Vec) :=
  [{invtext}]

def cfg13 : Config := ⟨13,29,monicLow.map (fromInt 13),inverseDirectory⟩

section Program
variable {{R : Type u}} [Arithmetic R]

def spacing (z : R) : R := divR (horner z spacingNum) (horner z spacingDen)

def gateProgram (z : R) : Trio R :=
  let v := spacing z
  let T := divR (bihorner z v centerTCoeffs) (numR 720)
  let L := divR (bihorner z v centerLCoeffs) (numR 5040)
  let M := divR (bihorner z v centerMCoeffs) (numR 5040)
  let a := divR (z*L) T
  let c := divR (z*M) T
  let ans := anchorCore z v a c
  ⟨T,ans.1,ans.2⟩

end Program

def vGates : Trio Value :=
  @gateProgram Value (vOps cfg13) (vMul cfg13 (vRoot cfg13) (vInv cfg13 (iConst cfg13 11)))

def allPassed : Bool :=
  (vInv cfg13 vGates.r0).passed && (vInv cfg13 vGates.r1).passed && (vInv cfg13 vGates.r2).passed

end RKResearch.Certified.MixedResidue
end
'''

def main():
    p=argparse.ArgumentParser()
    p.add_argument('research',type=Path)
    p.add_argument('--write',type=Path)
    p.add_argument('--verify',type=Path)
    a=p.parse_args()
    data=scalar_data(a.research/PROJ)
    _,tab=finite(data,13)
    finite(data,23)
    lean=make_lean(data,tab)
    if a.write:
        a.write.write_text(lean)
    if a.verify:
        assert a.verify.read_text()==lean

if __name__=='__main__':
    main()
