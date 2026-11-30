#!/usr/bin/env python3
"""Regenerate the concrete whole-quotient unit directory for the five repeat hits."""
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations
from pathlib import Path
from functools import reduce
import argparse
import sympy as s

def replay(data, prime):
    _, low, den, num, scalars=data
    Y=s.Symbol("Y")
    poly=lambda x:s.Poly(x,Y,modulus=prime)
    f=poly(Y**30-sum(a*Y**j for j,a in enumerate(low)))
    assert f.degree()==30
    zero,one=poly(0),poly(1)
    def inp(a): return tuple(int(a.nth(i))%prime for i in range(30))
    inv_records={}
    def mul(a,b): return (a*b).rem(f)
    def inv(a):
        k=inp(a)
        if k not in inv_records:
            assert s.gcd(a,f).degree()==0
            b=s.invert(a,f).rem(f)
            assert mul(a,b)==one
            inv_records[k]=b
        return inv_records[k]
    def div(a,b): return mul(a,inv(b))
    def read(x,lst): return reduce(lambda b,a:a+mul(x,b),reversed(lst),zero)
    def int_read(x,lst): return read(x,[poly(k) for k in lst])
    def prod(xs): return reduce(mul,xs,one)
    z=div(poly(Y),poly(11))
    v=div(int_read(z,num),int_read(z,den))
    T,L,M=[div(read(v,[int_read(z,rs) for rs in rows]),poly(d))
           for d,rows in scalars]
    a,c=div(mul(z,L),T),div(mul(z,M),T)
    fixed=[one,a,c,z-one-2*v,z-one-v,z-one]
    sep=prod(fixed[i]-fixed[j] for i,j in combinations(range(6),2))
    K=[prod([v,v,v-one]),-prod([v,v-2,2*v-one]),div(prod([v-2,v-one,v-one]),poly(2))]
    def nodal_mean(xs):
        cs=[one]
        for x in xs: cs=[-mul(x,cs[0])]+[cs[i-1]-mul(x,cs[i]) for i in range(1,len(cs))]+[cs[-1]]
        return sum((div(prod([b,(z**i).rem(f)]),poly(i+1)) for i,b in enumerate(cs)),zero)
    Wk=nodal_mean(fixed)
    outputs=[T,sep]
    degs=[]
    for hit in range(1,6):
        t=fixed[hit]
        k=poly(4)-t
        κ=mul(t,k)-2
        W0=nodal_mean([k]+fixed[1:])
        chosen=[i for i in (3,4,5) if i!=hit][:2]
        U,V=[],[]
        for i in chosen:
            r=fixed[i]
            U.append(mul(k-r,W0)+prod([r-one,κ,Wk]))
            V.append(mul(read(z-r,K),nodal_mean([k]+fixed[:i]+fixed[i+1:])))
        determinant=mul(U[0],V[1])-mul(U[1],V[0])
        outputs.append(determinant)
        degs.append(determinant.degree())
    for t in outputs: inv(t)
    print(f'prime {prime}: {len(inv_records)} explicit inverses; determinant degrees {degs}')
    print('final identifying vector first coefficients:', [list(inp(t))[:4] for t in outputs])
    return [(list(k),list(inp(v))) for k,v in inv_records.items()]

def make(rows):
    text=',\n   '.join(f'({a}, {b})' for a,b in rows)
    return f'''module

public import SDIRKSevenRepeatProgram

@[expose] public section

namespace RKResearch.Certified.MixedResidue

def repeatInverseDirectory : List (Vec×Vec) :=
  [{text}]

def repeatCfg : Config := {{ cfg13 with inverses := repeatInverseDirectory }}

def repeatReadValues : List Value :=
  @repeatGateProgram Value (vOps repeatCfg)
    (vMul repeatCfg (vRoot repeatCfg) (vInv repeatCfg (iConst repeatCfg 11)))

def repeatPassed : Bool :=
  repeatReadValues.all (fun g=>(vInv repeatCfg g).passed)

end RKResearch.Certified.MixedResidue
end
'''

def main():
    p=argparse.ArgumentParser()
    p.add_argument('research',type=Path)
    p.add_argument('--write',type=Path)
    p.add_argument('--verify',type=Path)
    a=p.parse_args()
    root=a.research.resolve()
    source=root/'strict-sdirk7-native-mixed-concrete'/'generate-receipt.py'
    spec=spec_from_file_location('prior_mixed_projection',source)
    m=module_from_spec(spec)
    spec.loader.exec_module(m)
    data=m.scalar_data(root/m.PROJ)
    t=make(replay(data,13))
    replay(data,23)
    if a.write: a.write.write_text(t)
    if a.verify: assert a.verify.read_text()==t

if __name__=='__main__': main()
