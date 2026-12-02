"""All fixed second-thirteen eigenline and actual last-two ratio gates."""
from fractions import Fraction as Q
from itertools import permutations
from importlib.util import module_from_spec,spec_from_file_location
from pathlib import Path
from math import prod
from flint import nmod_poly
import sys
sys.dont_write_bytecode=True
source=(Path(__file__).resolve().parents[1]
        /"erk12-nineteen-literal-noncomplementary-tenth-complete"/"replay.py")
spec=spec_from_file_location('first10_scalar',source);R=module_from_spec(spec);spec.loader.exec_module(R)
A=R.A
A.SPLITS.update({1013:(347,468,507,546,667),1549:(238,392,775,1158,1312)})

def check(prime, expected):
    roots,cards,f,_=A.fixed(prime)
    omega=lambda a:A.ev(A.J(cards[a]),1)
    jF={a:A.J(A.divlin(A.F,a)) for a in roots}
    rows=[]
    for x,y in permutations(roots,2):
        sites=[a for a in roots if a!=x]
        K={a:A.unit(A.ev(jF[a],y)/f[y]-A.ev(jF[a],x)/f[x],prime) for a in sites}
        U=[[0]*(i+2)+[Q(1,i+2)] for i in range(5)]
        JU=[A.J(u) for u in U]
        H={a:[A.ev(w,a)-f[a]*A.ev(w,x)/f[x] for w in JU] for a in sites}
        I={a:[K[a]*A.ev(w,a)/A.unit(a*(a-x),prime) for w in U] for a in sites}
        model=[[A.ev(u,x) for u in U],H[y]]+[I[a] for a in sites[:3]]
        d=A.det(model,prime);assert d
        T=[]
        for i in range(3):
            q=R.solve(model,[0,0]+[a**i for a in sites[:3]],prime)
            out=A.interp(sites,[sum(u*v for u,v in zip(q,H[a]))*K[a]/(a*(a-x))
                                for a in sites],prime)
            assert A.md(A.ev(out,y),prime)==0
            T.append(nmod_poly([A.md(u,prime) for u in A.divlin(out,y)],prime))
        adv=lambda r:[sum(r[i]*int(T[j][i]) for i in range(3))%prime for j in range(3)]
        tt=A.det([[int(T[j][i]) for j in range(3)] for i in range(3)],prime)
        for c,d0 in permutations([a for a in sites if a!=y],2):
            dc,dd=1-c,1-d0
            gamma_d=-omega(d0)*dd*dd/2
            gamma_c=omega(c)*dc*dc*(Q(dc,dd)-Q(3,2))
            Fp=A.derivative(A.F)
            ell=[A.md(gamma_c*A.ev(Fp,c)*c**j/K[c]-gamma_d*A.ev(Fp,d0)*d0**j/K[d0],prime) for j in range(3)]
            oo=A.det([ell,adv(ell),adv(adv(ell))],prime)
            assert oo and tt
            rows.append((d,tt,oo))
    receipt=tuple(prod(x)%prime for x in zip(*rows))
    assert len(rows)==120 and receipt==expected
    print(f"120 actual reflected eigenline tests: {receipt} mod {prime}")


if __name__=="__main__":
    for p, expected in ((181,(29,114,72)),(479,(92,108,86)),
                        (1013,(951,9,461)),(1549,(1129,1524,1246))):
        check(p,expected)
