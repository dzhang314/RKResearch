#!/usr/bin/env python3
"""Exact integer norm projection for the standard-order double-pure hidden A/A chart."""
from argparse import ArgumentParser
from pathlib import Path
from importlib.util import module_from_spec,spec_from_file_location
from time import monotonic
import json
from flint import fmpz_poly,nmod_poly


def make_models(root):
    p=root/'strict-sdirk7-eight-real-hidden-head'/'solve.py'
    spec=spec_from_file_location('hidden_original',p)
    H=module_from_spec(spec); spec.loader.exec_module(H)
    from causal import profile,adv,cross
    a,b,c=H.al,H.be,H.A
    z,u,v=H.z,H.u,H.v
    g,k=profile('A',u),profile('A',v)
    g1,k1=adv(g),adv(k)
    t,l,m=cross(g,k1),cross(g,k1,1),cross(g1,k,1)
    s0,s1,s2=[cross(g,k,i) for i in range(3)]
    q,c1,c2=cross(g1,k1),c*z*l-b*t,c*z*(t*s2-m*s1)-b*(t*s1-m*s0)
    Q=(q,c1,c2); S=(5040*36*128*2,5040*6*128*2,5040**2*6*256**2)
    B=[]
    for f,n in zip(Q,S):
        g=H.coeffs(f.subs(u,a/4),EXACT=False)
        cols={ij:[x*n for x in row] for ij,row in g.items()}
        assert all(getattr(w, "q", 1)==1 for row in cols.values() for w in row)
        ifn=[0]*6
        degz=max(i for (i,j) in cols)
        degv=max(j for (i,j) in cols)
        B.append([tuple(fmpz_poly([int(cols.get((i,j),ifn)[r])
                         for i in range(degz+1)]) for r in range(6)) for j in range(degv+1)])
    assert tuple(len(v)-1 for v in B)==(3,3,6)
    return H,B


def exact_norms(root):
    H,(Q,C1,C2)=make_models(root)
    G=[[(k,t) for k,t in enumerate(H.MTAB[i][j]) if t] for i in range(6) for j in range(6)]
    z=fmpz_poly()
    one=fmpz_poly([1])
    zz=(z,)*6
    oo=(one,)+zz[1:]
    def mult(a,b):
        C=[fmpz_poly() for _ in range(6)]
        for i,x in enumerate(a):
            if not x:continue
            for j,y in enumerate(b):
                if not y:continue
                v=x*y
                for k,n in G[6*i+j]: C[k]+=v*n
        return tuple(C)
    def add(a,b,sign):return tuple(x+sign*y for x,y in zip(a,b))
    def det(rows,zero,unit,multiply,plus):
        bank={0:unit}
        for row in rows:
            new={}
            for m,f in bank.items():
                for j,g in enumerate(row):
                    if (m>>j)&1 or not any(g):continue
                    b=m|(1<<j)
                    sign= -1 if (m>>(j+1)).bit_count()%2 else 1
                    new[b]=plus(new.get(b,zero),multiply(f,g),sign)
            bank=new
        return bank[(1<<len(rows))-1]
    def norm(q):
        M00=[]
        for i in range(6):
            values=list(zz); values[i]=one
            M00.append(mult(q,values))
        # Scalar polys are wrapped as length-1 tuples, for the same exact determinant.
        return det([[(x,) for x in row] for row in M00],(z,),(one,),
                  lambda a,b:(a[0]*b[0],), lambda a,b,d:(a[0]+d*b[0],))[0]
    for found,example in [(C1,(8,29,48,174)),(C2,(13,55,78,330))]:
        a,b=len(Q)-1,len(found)-1
        # Ascending shifted rows exactly as in fixedSylvester: first b-bank,
        # then a-bank. Both leading drops remain inside the fixed size.
        S=[[found[j-i] if 0<=j-i<len(found) else zz for j in range(a+b)]
           for i in range(a)]
        S += [[Q[j-i] if 0<=j-i<len(Q) else zz for j in range(a+b)] for i in range(b)]
        projection=det(S,zz,oo,mult,add)
        v0=min(i for row in projection for i,x in enumerate(row.coeffs()) if x)
        v1=max(row.degree() for row in projection)
        pol=norm(projection)
        z0=min(i for i,x in enumerate(pol.coeffs()) if x)
        z1=pol.degree()
        assert (v0,v1,z0,z1)==example
        print('exact v-resultant z edges',v0,v1,'scalar norm edges',z0,z1,flush=True)
        coeffs=[int(pol[i]) for i in range(z0,z1+1)]
        for x in (coeffs[0],coeffs[-1]):assert x%101!=0
        yield nmod_poly([x%101 for x in coeffs],101)


def emit(d):
    return '''module
public import SDIRKSevenHiddenSpectralProgram

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

def exactHiddenASpectral : HiddenASpectralWitness where
  bezF := '''+str(d['bezF'])+'''
  bezG := '''+str(d['bezG'])+'''

end RKResearch.Certified.MixedResidue.AAFour
end
'''


if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('root',type=Path)
    parser.add_argument('data',type=Path)
    parser.add_argument('--emit',type=Path)
    parser.add_argument('--generate',action='store_true')
    opt=parser.parse_args()
    tick=monotonic()
    p,q=exact_norms(opt.root.resolve())
    assert (p.degree(),q.degree())==(126,252)
    if opt.generate:
        g,a,b=p.xgcd(q)
        assert g==1 and p*a+q*b==1
        d=dict(bezF=[int(x) for x in a.coeffs()],bezG=[int(x) for x in b.coeffs()])
        opt.data.write_text(json.dumps(d,separators=(',',':'))+'\n')
    else: d=json.loads(opt.data.read_text())
    a,b=(nmod_poly(d[k],101) for k in ('bezF','bezG'))
    assert p*a+q*b==1
    print('full exact-test residue degrees',p.degree(),q.degree(),
          'Bezout degrees',a.degree(),b.degree(),'seconds',round(monotonic()-tick,2))
    if opt.emit:opt.emit.write_text(emit(d))

