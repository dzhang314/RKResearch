#!/usr/bin/env python3
"""Independent polynomial-gcd replay in the full two-component rank-60 residue ring."""
from argparse import ArgumentParser
from importlib.util import spec_from_file_location,module_from_spec
from pathlib import Path
from functools import reduce
from itertools import combinations
import json,sys
from flint import nmod_poly

p=ArgumentParser(description=__doc__)
p.add_argument('research',type=Path)
p.add_argument('projection',type=Path)
p.add_argument('--write',type=Path)
p.add_argument('--read',type=Path)
p.add_argument('--lean',type=Path)
args=p.parse_args()
path=args.research.resolve()/'strict-sdirk7-eight-real-singular-ghosts'/'check-singular.py'
spec=spec_from_file_location('sg',path); j=module_from_spec(spec);sys.modules[spec.name]=j;spec.loader.exec_module(j)
s=j.s;z,u,v=j.z,j.u,j.v

def model_record(row):
    front=row['front']; p=23 if front=='Z' else 31
    leading=row['z30'][-1][0]
    assert row['z30'][-1] in ([11,0],[88,0])
    sInv=pow(leading,-1,p)
    roots=[k for k in range(p) if (k*k-2*k-1)%p==0]
    assert len(roots)==2
    A,B=roots
    def generate(a):
        F0=nmod_poly([(x+y*a)%p for x,y in row['z30']],p)
        F=nmod_poly([leading**(30-i)*sInv*int(F0[i])%p for i in range(31)],p)
        # Y=leading*z so F=leading^29*f(Y/leading).
        assert F.degree()==30 and int(F[30])==1
        def scalar(c):return nmod_poly([c%p],p)
        def poly(col):
            return nmod_poly([(x+y*a)*pow(sInv,i,p)%p for i,(x,y) in enumerate(col)],p)%F
        def m(x,y):return (x*y)%F
        def prod(xs):return reduce(m,xs,scalar(1))
        def gcd_inv(x):
            g,c,d=x.xgcd(F)
            assert g==1 and c*x+d*F==1
            return c%F
        z0=nmod_poly([0,sInv],p)
        phi0,phi1=poly(row['quarticReads'][1][0]),poly(row['quarticReads'][1][1])
        b11=gcd_inv(phi1)
        v0=m(-phi0,b11)
        A0=scalar(a)
        def expr(e):
            r=scalar(0)
            for (x,y,w),c in s.Poly(e,z,u,v,domain=s.QQ).terms():
                t=int(c.p)*pow(int(c.q),-1,p)%p
                r+=prod([scalar(t),z0.pow_mod(x,F),A0.pow_mod(y,F),v0.pow_mod(w,F)])
            return r%F
        t,l,m0=[expr(120960*x) for x in j.center_models(front,'A')]
        w=3-a if front=='Z' else 1+2*a
        XX=[m(t,scalar(1+a)),m(t,scalar(w)),m(z0,l),m(z0,m0)]
        XX.extend(m(t,z0-1-i*v0) for i in (2,1,0))
        H=m(z0,t)
        kap=scalar(1)+2*v0-m(v0,v0)
        D=[]; W=[]
        for i in range(7):
            coeff=[scalar(1)]
            for k,x in enumerate(XX):
                if i==k:continue
                r=[scalar(0)]+coeff
                for d,c in enumerate(coeff):r[d]-=m(x,c)
                coeff=r
            D.append(sum((m(c,XX[i].pow_mod(k,F)) for k,c in enumerate(coeff)),scalar(0))%F)
            W.append(sum((m(c,H.pow_mod(k,F))* (420//(k+1)) for k,c in enumerate(coeff)),scalar(0))%F)
        guard=prod([t,kap,*W])
        R=[m(XX[6]-x,m(-kap,W[5]))+m(x-XX[5],-W[6]) for x in XX]
        h0=prod([W[0],scalar(2*a),R[1]])
        h1=prod([W[1],scalar(4-2*a if front=='Z' else a+2),R[0]])
        M=[m(XX[1]-x,h0)+m(x-XX[0],h1) for x in XX]
        S=sum((prod([R[i],R[i],M[i],M[i],*[m(D[k],W[k]) for k in range(7) if k!=i]]) for i in range(7)),scalar(0))%F
        # Independent exact coverage on literal original crossing values at this common read.
        Q,P=j.ca(front,'A')
        assert expr(Q)==expr(P)==0
        invs=[b11,gcd_inv(guard),gcd_inv(S)]
        print(front, 'mod',p, 'u=',a, 'literal scaled full ring deg',F.degree(),
              'factor degrees', sorted(map(lambda x:x[0].degree(),F.factor()[1])),
              'gap/guard/gate inverse degrees',[f.degree() for f in invs],flush=True)
        return invs
    L1,L2=(generate(a) for a in roots)
    # Reassemble every coefficient of all three witnessed inverses in the
    # basis 1,u after evaluation at both distinct roots of kappa mod p.
    def cof(f,g):
        h=pow(B-A,-1,p)
        out=[]
        for i in range(30):
            c=(int(g[i])-int(f[i]))*h%p
            out.append([(int(f[i])-A*c)%p,c])
        return out
    b1,guard,square=[cof(f,g) for f,g in zip(L1,L2)]
    return dict(front=front,prime=p,leadInv=sInv,gapInv=b1,guardInv=guard,squareInv=square)

out=[model_record(r) for r in json.loads(args.projection.read_text())]
if args.write:args.write.write_text(json.dumps(out,separators=(',',':'))+'\n')
if args.read:assert out==json.loads(args.read.read_text())
if args.lean:
    s='''module
public import SDIRKSevenSingularUnitProgram

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour
'''
    for d in out:
        s+=f'''
def singularUnits{d['front']} : SingularUnitCertificate where
'''
        s+=''.join(f"  {n} := {json.dumps(d[n],separators=(',',':'))}\n" for n in ('leadInv','gapInv','guardInv','squareInv'))
    args.lean.write_text(s+'\nend RKResearch.Certified.MixedResidue.AAFour\nend\n')
