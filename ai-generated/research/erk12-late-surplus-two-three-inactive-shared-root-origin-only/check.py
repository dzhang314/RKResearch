#!/usr/bin/env python3
"""Exact necessary identities for an inactive shared root, including old and new clean labels."""
from pathlib import Path
from math import factorial
from functools import reduce
import importlib.util
import flint

def sibling(name):
    path=Path(__file__).resolve().parent.parent/name/'check.py'
    spec=importlib.util.spec_from_file_location('source_'+name.replace('-','_'),path)
    m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m

def coeffs(f,cc):
    out=[cc.constant(1)]
    for u in f:
        v=[cc.constant(0)]*(len(out)+1)
        for i,k in enumerate(out):v[i]-=u*k;v[i+1]+=k
        out=v
    return out

def main():
    old=sibling('erk12-late-surplus-two-three-shared-half-double-complete')
    lead=sibling('erk12-late-surplus-two-three-unmarked-shared-complete');lead.symbolic()
    dat=sibling('erk12-late-surplus-two-three-z3-row-rank').original_polynomials()
    c=flint.fmpz_mpoly_ctx.get(('z','r','t','x'),'lex');Z,_,_,_=c.gens()
    a=lead.pri(c.from_dict(dat['fr']).resultant(c.from_dict(dat['R3']),'r'))
    N=a//(Z**29*(Z-2)**17);assert a==N*Z**29*(Z-2)**17 and N.degrees()==(149,0,125,0)
    p=109;cc=flint.nmod_mpoly_ctx.get(('z','r','t','x'),p,'lex');z,r,t,x=cc.gens()
    uni=lambda s:lead.univar(s,2,p)
    n=lead.red(N,cc,p)
    Tn=cc.from_dict({(i,0,125-j,0):int(a) for (i,_,j,_),a in n.to_dict().items()})
    cv=lambda key:cc.from_dict({m:int(a)%p for m,a in dat[key].items()})
    fr,A,Zq=map(cv,['fr','A','Zq'])
    X=flint.nmod_poly([0,1],p);Pz=3*z*z-15*z+20;F=X*old.D5(X)
    for xi,name in [(55,'midpoint'),(71,'quartic')]:
        if xi==71:
            h=flint.nmod_poly([1,-18,84,-132,66],p);assert not h(xi) and h.derivative()(xi)
        Xp,rem=divmod(old.D5(X),X-xi);assert not rem and Xp.degree()==4
        def cal(hom):
            def ev(Y):
                return sum((int(a)*Y**i*(t**(4-i) if hom else t**i) for i,a in enumerate(Xp.coeffs())),cc.constant(0))
            s=z*z*Pz*ev(cc.constant(2))-8*ev(z);u=s//(z-2)
            assert u*(z-2)==s and u.degrees()[:3]==(3,0,4)
            return u
        def project(S,ps,deg,goal):
            # No cancellation if a modular z leader drops. Compute a fixed-degree Sylvester resultant.
            C=cc.from_dict({(0,0,j,0):int(a) for (i,rr,j,xx),a in S.to_dict().items() if i==3})
            lc=uni(C);U=[uni(S.resultant(v,'z')) for v,bound in ps]
            assert [w.degree() for w in U]==deg and lc.gcd(U[-1]).degree()==0
            fixed=[w*lc**(bound-v.degrees()[0]) for w,(v,bound) in zip(U,ps)]
            g=reduce(lambda a,b:a.gcd(b),fixed)
            assert g==X**goal
        # Old nonzero clean readings are genuine scalar fits, not values of the rational continuation.
        S=cal(True);Y=xi*t
        for first in [True,False]:
            er=Y if first else r;b=coeffs([0,1,2,z,er],cc)
            J=sum(v*pow(i+1,-1,p)*Y**(i+1) for i,v in enumerate(b))
            def spec(key):
                d={};dat0=dat[key];nt=max(m[2] for m in dat0)
                for (i,j,k,h),v in dat0.items():
                    l=j if first else h;m=(i,0 if first else j,nt-k+l,h if first else 0)
                    d[m]=(d.get(m,0)+int(v)*pow(xi,l,p))%p
                return cc.from_dict(d)
            if first:
                project(S,[(J,1),(spec('R3'),34),(Tn,149)],[22,202,935],11)
            else:
                f,a,q=map(spec,['fr','A','Zq'])
                assert [o.degrees()[1] for o in [J,f,a,q]]==[1,4,4,3]
                ns=[f.resultant(J,'r'),a.resultant(J,'r'),q.resultant(J,'r'),f.resultant(a,'r'),Tn]
                project(S,list(zip(ns,[8,12,8,48,149])),[116,126,98,268,935],38)
        print(name,'old r and x zero-read tests: padded gcd T^11 and T^38')
        # Either new early clean is the shared root; the other one remains an unknown k.
        S=cal(False)
        B=coeffs([0,2*t,z*t,r*t,x*t],cc)
        mom=lambda j,i:factorial(j)*factorial(i)*pow(factorial(i+j+1),-1,p)%p
        Pb=F//(X-xi);assert not F%(X-xi)
        omega=sum(int(v)*mom(2,i) for i,v in enumerate(Pb.coeffs()))*pow(int(F.derivative()(xi))*(1-xi)**2,-1,p)%p
        Be=sum(v*pow(xi,i,p) for i,v in enumerate(B))
        ms=[sum(v*mom(j,i) for i,v in enumerate(B))-Be*(omega*pow(1-xi,j,p)%p) for j in range(2,7)]
        scales=[1,3,8,20];u=[val*pow(h,-1,p) for val,h in zip(ms,scales)];v=[val*pow(h,-1,p) for val,h in zip(ms[1:],scales)]
        pp=lambda i,j:u[i]*v[j]-u[j]*v[i]
        aa,bb,dd=pp(2,3),-pp(1,3),pp(1,2);ee,ff,gg=pp(1,2)+pp(0,3),-pp(0,2),pp(0,1)
        D=aa*(ee*gg-ff*ff)-bb*(bb*gg-ff*dd)+dd*(bb*ff-ee*dd)
        assert D.degrees()==(6,6,24,6)
        assert [q.degrees()[3] for q in [A,Zq]]==[2,3]
        k=[q.resultant(D,'x') for q in [A,Zq]]
        assert [q.degrees()[1] for q in k]==[36,36] and fr.degrees()[1]==4
        ns=[fr.resultant(q,'r') for q in k]
        project(S,list(zip(ns+[n],[384,336,149])),[1872,2106,765],36)
        print(name,'new inactive clean, both orders: raw determinant degrees 1872,2106,765; padded gcd t^36')
    print('all nonzero inactive shared roots excluded on the specified (2,3) chart; the origin remains')
if __name__=='__main__':main()
