#!/usr/bin/env python3
"""Regenerate the old H table and verify the smaller exact pseudo-resultant."""
from importlib.util import spec_from_file_location,module_from_spec
from pathlib import Path
import argparse


def data(root):
    path=root/'strict-sdirk7-native-aa-ingress'/'generate-aa-w-projection.py'
    spec=spec_from_file_location('aa_primary_older',path)
    p=module_from_spec(spec);spec.loader.exec_module(p)
    m=p.load_complete(root)
    Q,_,D,_,H=m.projection()
    def coeff(A,i):
        return m.SYM.from_dict({(a,0,c):x for (a,b,c),x in A.terms() if b==i})
    q=[coeff(Q,i) for i in range(4)]
    d=[coeff(D,i) for i in range(12)]
    l=q[3]
    T=d[9:12]
    scale=m.SYM.constant(1)
    for j in range(8,-1,-1):
        a,b,c=T
        scale*=l
        T=[-c*q[0]+scale*d[j],l*a-c*q[1],l*b-c*q[2]]
    r=[*T,m.SYM.constant(0)]
    def w(i,j):return q[i]*r[j]-q[j]*r[i]
    a,b,c,d,e,f=w(1,0),w(2,0),w(3,0),w(3,0)+w(2,1),w(3,1),w(3,2)
    J=a*(d*f-e*e)-b*(b*f-e*c)+c*(b*e-d*c)
    assert J==-1024*l**19*H
    assert H.degrees()==(33,0,92) and len(H.to_dict())==3101
    assert J.degrees()==(33,0,206) and len(J.to_dict())==6977
    print('nine-step quadratic pseudo-remainder: full exact det = -1024 l^19 H, H (33,92), 3101 terms')
    h={tuple(map(int,i)):int(c) for i,c in H.terms()}
    return [[h.get((i,0,j),0) for j in range(93)] for i in range(34)]


def render(rows):
    recs='\n\n'.join(f'def hRow{i} : List Int :=\n  {r}' for i,r in enumerate(rows))
    allrows=', '.join(f'hRow{i}' for i in range(len(rows)))
    return f'''module

public import SDIRKSevenAASecondaryDProgram

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

{recs}

def secondaryHCoeffs : List (List Int) :=
  [{allrows}]

end RKResearch.Certified.MixedResidue.AAFour
end
'''


def main():
    p=argparse.ArgumentParser()
    p.add_argument('research',type=Path)
    p.add_argument('--write',type=Path)
    p.add_argument('--verify',type=Path)
    a=p.parse_args()
    text=render(data(a.research.resolve()))
    if a.write:a.write.write_text(text,encoding='utf-8')
    if a.verify:assert a.verify.read_text(encoding='utf-8')==text


if __name__=='__main__':
    main()
