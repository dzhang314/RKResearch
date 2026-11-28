#!/usr/bin/env python3
"""Complete new-S fourth exclusion with exact bounded CRT (no fifth needed)."""
from pathlib import Path
from math import gcd,lcm
from functools import reduce
from flint import fmpz_mpoly_ctx,fmpz_poly
import argparse
import sys
from check_small_charts import *
crtpath=Path(__file__).resolve().parent.parent.parent/'sdirk-eight-all-dirty-seven-quadratic-last-rear-disjoint-final'
sys.path.insert(0,str(crtpath))
from guarded_crt import resultant,fast_kernel
arg=argparse.ArgumentParser()
arg.add_argument('--backend',help='Optional existing FLINT multipoint shared library')
args=arg.parse_args()
opt=fast_kernel(args.backend) if args.backend else None

P,Qr=(strip(G.resultant(row,'s'),(*base,HD)) for row in rear_nodal)
assert deg(P)==deg(Qr)==(107,51,0)
IC=fmpz_mpoly_ctx.get(('h','u'),ordering='lex')
def integer(z):
    D=z.to_dict();l=lcm(*(int(c.denominator) for c in D.values()))
    assert all(not k for i,j,k in D)
    dd={(i,j):l*int(x.numerator)//int(x.denominator) for (i,j,k),x in D.items()}
    g=reduce(gcd,dd.values());assert g
    return IC.from_dict({e:x//g for e,x in dd.items()})
def fromint(z):return C.from_dict({(i,j,0):int(t) for (i,j),t in z.to_dict().items()})
def iz(p):
    D=p.to_dict();assert all(j==0 for i,j in D)
    return fmpz_poly([D.get((i,0),0) for i in range(p.degrees()[0]+1)])
def ip(q):
    d=lcm(*(int(z.denominator) for z in q.coeffs()))
    a=[d*int(z.numerator)//int(z.denominator) for z in q.coeffs()]
    g=reduce(gcd,a);assert g
    return fmpz_poly([z//g for z in a])
Fz,Pz,Qz=map(integer,(FL,P,Qr))
A=iz(resultant(Fz,Pz,opt));B=iz(resultant(Fz,Qz,opt))
assert A.degree()==B.degree()==4410
Hc=A.gcd(B)
for g in base:
    if deg(g)[1]==0:
        b=iz(integer(g))
        while Hc.degree()>0:
            e=Hc.gcd(b)
            if e.degree()<1:break
            Hc,r0=divmod(Hc,e);assert not r0
F3,F12=[f for f,e in hfac if (f.degree(),e) in ((3,4),(12,4))]
assert [F3.degree(),F12.degree(),trace_h.degree()]==[3,12,62]
expected=ip(F3)**4*ip(F12)**4*ip(trace_h)**10
def prim(p):
    return p//(p.content() if p.leading_coefficient()>0 else -p.content())
assert Hc.degree()==680 and prim(Hc)==prim(expected)
assert sorted((f.degree(),e) for f,e in Hc.factor()[1])==[(3,4),(12,4),(62,10)]
print('exact h resultant gcd = lower C-ghost factors^4 times actual trace-loss factor^10',flush=True)
for f,p,h0,u0,power in ((F3,13,8,4,1),(F12,31,1,5,1),(trace_h,19,14,13,2)):
    assert isprime(p)
    hf=nmod_poly([int(v)%p for v in ip(f).coeffs()],p)
    assert hf.degree()==f.degree() and hf(h0)==0 and hf.derivative()(h0)!=0
    aa,bb,cc=(red(fromint(z),p,[(0,h0)],1) for z in (Fz,Pz,Qz))
    assert (aa.degree(),bb.degree(),cc.degree())==(25,51,51)
    assert aa.gcd(bb).gcd(cc)==nmod_poly([-u0,1],p)**power
    # Exact line in the genuine coefficient field, not a merely finite-field guard.
    t=symbols('t')
    K=QQ.alg_field_from_poly(Poly(sum(t**i*QQ.to_sympy(QQ.convert(f[i]))
        for i in range(len(f))),t,domain=QQ)); eta=K.unit
    UR,uu=ring('uu',K)
    hp=[eta**i for i in range(1+max(deg(z)[0] for z in (FL,P,Qr,HD,HN,base[8])))]
    def eu(z):
        D={}
        for (i,j,k),v in z.to_dict().items():
            assert not k
            D[j,]=D.get((j,),K.zero)+K.convert(QQ.convert(v))*hp[i]
        return UR.from_dict({a:b for a,b in D.items() if b})
    urows=tuple(map(eu,(FL,P,Qr)))
    guard=eu(HD).gcd(eu(HN)) if f.degree()==62 else eu(base[8]).gcd(urows[0])
    assert guard.degree()==1
    gg=guard**power
    assert all(not q.rem(gg) for q in urows)
    print('exact degree',f.degree(),'all u roots on forbidden line, multiplicity',power,
          'via simple degree-stable place',p,h0,u0,flush=True)
print('all physical new-fourth singleton cases excluded without any fifth chronology')
