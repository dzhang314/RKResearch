#!/usr/bin/env python3
from importlib.util import spec_from_file_location, module_from_spec
from argparse import ArgumentParser
from pathlib import Path
import json

def generate(research):
    other=research/'strict-sdirk7-eight-real-fourth-seam'/'check-fourth-seam.py'
    s=spec_from_file_location('seam',other); m=module_from_spec(s); s.loader.exec_module(m)
    U,V,Z=m.U,m.V,m.Z; C=m.ZK
    Q,_,F=m.causal_core()
    k = 1+2*U-U**2
    def H2(t,x):
        return 2*t*t*(t-1)-2*t*(t-2)*(2*t-1)*x+(t-2)*(t-1)**2*x*x
    R=H2(V,Z-1-U)-k*H2(V,Z-1)
    H=4*V**3-12*V**2+3*V+2
    def phi(t):
        return (-2*t*t*(2*t-1),Z*t*(t-1)**2,-Z**2*(t-2)*(t-1)*(2*t-1),
                Z**3*(t-2)*(2*t*t-6*t+3))
    A,B=phi(U),phi(V)
    gram=((6300,12600,1260,105),(12600,24480,2340,180),
          (1260,2340,210,15),(105,180,15,1))
    P=sum(c*A[i]*B[j] for i,row in enumerate(gram) for j,c in enumerate(row))
    def vvec(A):
        return [C.from_dict({(i,0,k):x for (i,j,k),x in A.terms() if j==n}) for n in range(4)]
    def bez(a,b):
        def w(i,j):return a[i]*b[j]-a[j]*b[i]
        A,B,C,D,E,F=(w(1,0),w(2,0),w(3,0),w(3,0)+w(2,1),w(3,1),w(3,2))
        return A*(D*F-E*E)-B*(B*F-E*C)+C*(B*E-D*C)
    def table(A):
        if not A: return []
        au,_,az=A.degrees()
        d=A.to_dict()
        rows=[]
        for i in range(int(au)+1):
            xs=[int(d.get((i,0,k),0)) for k in range(int(az)+1)]
            while xs and not xs[-1]:xs.pop()
            rows.append(xs)
        return rows
    ED=bez(vvec(Q),vvec(P))
    mult,rem=divmod(ED,Z**4*F)
    assert not rem and mult.is_constant()
    scale=int(mult.to_dict()[(0,0,0)])
    assert scale>0
    assert ED==scale*Z**4*F
    # Binding both subsequent determinant orientations to the earlier FLINT
    # exact short certificate, before optional separate modular replay.
    signs=[]
    for g in (R,H):
        a,b=bez(vvec(Q),vvec(g)),Q.resultant(g,'v')
        assert a==b or a==-b
        signs.append(1 if a==b else -1)
    lines=['module','public import SDIRKSevenAAPrimaryCoeffProgram','','@[expose] public section',
            'namespace RKResearch.Certified.MixedResidue.AAFour','']
    for name,val in [('thirdQTerms',Q),('thirdBare4Terms',P),('thirdRank2Terms',R),('thirdCubicTerms',H)]:
        lines+=['def '+name+' (i : Fin 4) : BivCoeff :=','  match i.val with']
        lines+=['  | '+(str(j) if j<3 else '_')+' => '+json.dumps(table(g)) for j,g in enumerate(vvec(val))]
        lines+=['']
    lines+=['def thirdFTerms : BivCoeff :=', '  ['+',\n   '.join(json.dumps(d) for d in table(F))+']','',
            f'def thirdFScale : Nat := {scale}',f'def thirdRankDetSign : Int := {signs[0]}',
            f'def thirdDoubleDetSign : Int := {signs[1]}','',
            'def thirdPrimaryDiff : BivCoeff :=','  letI : Arithmetic BivCoeff := bivArith',
            '  primaryDet thirdQTerms thirdBare4Terms ⊖ numR thirdFScale * primaryZ4 * thirdFTerms',
            '',
            'def thirdPrimaryPassed : Bool := thirdPrimaryDiff.all (fun r=>r.all (·==0))','',
            'end RKResearch.Certified.MixedResidue.AAFour','end','']
    return '\n'.join(lines)

if __name__=='__main__':
    ap=ArgumentParser()
    ap.add_argument('research',type=Path);ap.add_argument('out',type=Path)
    ap.add_argument('--verify',action='store_true')
    a=ap.parse_args(); t=generate(a.research)
    if a.verify: assert t==a.out.read_text()
    else: a.out.write_text(t)
