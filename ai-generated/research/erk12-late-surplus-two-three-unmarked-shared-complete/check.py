#!/usr/bin/env python3
"""Exact homogeneous line/cubic incidence and all physical marked-root collision cases."""
from pathlib import Path
from fractions import Fraction as Q
from math import lcm,comb,factorial
from functools import reduce
import importlib.util
import flint
import sympy as sy
def pri(v):return v//v.content()
def sibling(name):
    path=Path(__file__).resolve().parent.parent/name/'check.py'
    spec=importlib.util.spec_from_file_location('source_'+name.replace('-','_'),path);m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m
def make(dat):
 c=flint.fmpz_mpoly_ctx.get(('z','r','t','x'),'lex');z,r,t,x=c.gens();bc=[c.constant(1)]
 for a in [0,2*t,z*t,r*t,x*t]:
  ns=[c.constant(0)]*(len(bc)+1)
  for k,v in enumerate(bc):ns[k]-=a*v;ns[k+1]+=v
  bc=ns
 m=lambda j,i:Q(factorial(j)*factorial(i),factorial(i+j+1))
 aa=[1,3,8,20];den=lcm(*[(m(j+2+h,k)/aa[j]).denominator for j in range(4) for h in [0,1] for k in range(6)])
 U=[[sum(int(den*m(j+2+h,k)/aa[j])*v for k,v in enumerate(bc)) for j in range(4)] for h in [0,1]]
 a,b=U;P=lambda i,j:a[i]*b[j]-a[j]*b[i]
 M=[[P(2,3),-P(1,3),P(1,2)],[-P(1,3),P(1,2)+P(0,3),-P(0,2)],[P(1,2),-P(0,2),P(0,1)]]
 a,b,f=M[0];d,e,g=M[1];h,i,k=M[2];D=pri(a*(e*k-g*i)-b*(d*k-g*h)+f*(d*i-e*h))
 cv=lambda s:c.from_dict(dat[s]);return c,z,r,t,x,D,cv('fr'),cv('A'),cv('Zq')

def fastconv(J,pol,k,rev):
    nz,nr,nt,_=pol.degrees();Z=flint.fmpz_poly
    # Translate z and the eliminated r separately: this avoids expanding each input monomial twice.
    v=[[{} for _ in range(J.k)] for _ in range(nr+1)]
    for (iz,ir,it,ix),a in pol.to_dict().items():
        assert ix==0
        zs=([(nz-iz,1)] if rev else [(j,comb(iz,j)*2**(iz-j)) for j in range(min(iz+1,J.k))])
        for j,b in zs:
            if j<J.k:
                w=v[ir][j];w[it]=w.get(it,0)+int(a)*b
    out=[[Z() for _ in range(J.k)] for i in range(nr+1)]
    for ir,ls in enumerate(v):
        sc=[comb(ir,i)*k**(ir-i) for i in range(ir+1)]
        for j,d in enumerate(ls):
            if d:
                pol=Z([d.get(i,0) for i in range(max(d)+1)])
                for i,v0 in enumerate(sc):out[nr-i][j]+=v0*pol
    return [tuple(row) for row in out]

def red(f,cc,p):return cc.from_dict({m:int(v)%p for m,v in f.to_dict().items()})
def univar(v,i,p):
    d=v.to_dict();assert all(all(x==0 for j,x in enumerate(m) if j!=i) for m in d)
    return flint.nmod_poly([int(d.get(tuple(k if j==i else 0 for j in range(4)),0)) for k in range(v.degrees()[i]+1)],p)
def symbolic():
    # Every rational normal cubic point and any other point spanning a line through it.
    d=sy.symbols('d');w=sy.symbols('w:4');v=[1,d,d*d,d**3]
    P=lambda i,j:v[i]*w[j]-v[j]*w[i]
    M=sy.Matrix([[P(2,3),-P(1,3),P(1,2)],[-P(1,3),P(1,2)+P(0,3),-P(0,2)],[P(1,2),-P(0,2),P(0,1)]])
    assert all(sy.expand(a)==0 for a in M*sy.Matrix([1,d,d*d]))
def main():
    symbolic();old=sibling('erk12-late-surplus-two-three-shared-half-double-complete')
    source=sibling('erk12-late-surplus-two-three-z3-row-rank');dat=source.original_polynomials()
    c,z,r,t,x,D,fr,A,Zq=make(dat);p=109
    cc=flint.nmod_mpoly_ctx.get(('z','r','t','x'),p,'lex');zz,_,tt,_=cc.gens();X=flint.nmod_poly([0,1],p)
    a=pri(fr.resultant(c.from_dict(dat['R3']),'r'));N=a//(z**29*(z-2)**17)
    assert a==N*z**29*(z-2)**17 and N.degrees()==(149,0,125,0);n=red(N,cc,p)
    assert min(k[0]+125-k[2] for k in N.to_dict())==55 and max(k[0]+125-k[2] for k in N.to_dict())==265
    ns=[]
    for name,q,lo,hi,dT_bound in [('A',A,12,12,372),('Z',Zq,24,18,588)]:
        K=pri(q.resultant(D,'x'));nr=fr.degrees()[1]; assert nr==4 and K.degrees()[1]==36
        # Verified by exact Taylor coefficients over Q(t), not inferred from a prime.
        for rev,ex in [(False,lo),(True,hi)]:
            J=old.Jets(ex+1);fa=fastconv(J,fr,1,rev);fb=fastconv(J,K,1,rev)
            assert old.ordp(fa[-1])==0 and J.bez(fa,fb)==ex
        upper=36*fr.degrees()[0]+4*K.degrees()[0]-hi
        ff,kk=red(fr,cc,p),red(K,cc,p);assert ff.degrees()[1]==4 and kk.degrees()[1]==36
        raw=ff.resultant(kk,'r');m=raw//(zz-2)**lo
        assert raw==m*(zz-2)**lo and raw.degrees()[0]==upper and m.degrees()[0]==upper-lo
        assert 36*fr.degrees()[2]+4*K.degrees()[2]==dT_bound
        ns.append((m,dT_bound))
        print(name,'exact z=2 multiplicity',lo,'upper-degree loss',hi,'saturated z degree',m.degrees()[0])
    Pz=3*zz*zz-15*zz+20; Sp=(zz**3*Pz*old.D5(2*tt)-16*old.D5(zz*tt))//(zz-2)
    u=lambda s,nn:univar(s.resultant(nn,'z'),2,p)
    pols=[u(Sp,m) for m,_ in ns]+[u(Sp,n)]
    assert [q.degree() for q in pols]==[2304,2598,970] and reduce(lambda a,b:a.gcd(b),pols).degree()==0
    print('zero shared root: projected degrees 2304,2598,970 and gcd 1; degree-970 original guard retained')
    for xi,tip in [(55,'midpoint'),(71,'quartic')]:
        xp,rem=divmod(old.D5(X),X-xi);assert not rem
        if tip=='quartic':
            h=flint.nmod_poly([1,-18,84,-132,66],p);assert not h(xi) and h.derivative()(xi)
        Sm=(zz**2*Pz*sum(int(a)*(2*tt)**i for i,a in enumerate(xp.coeffs()))-8*sum(int(a)*(zz*tt)**i for i,a in enumerate(xp.coeffs())))//(zz-2)
        assert Sm.degrees()[0]==3
        pols=[u(Sm,m) for m,_ in ns]+[u(Sm,n)]
        assert [q.degree() for q in pols]==[1824,2010,765] and reduce(lambda a,b:a.gcd(b),pols)==X**36
        print(tip,'off both anchors: 1824,2010,765 and gcd t^36; original t and inverse integral')
        for anchor in [2,0]:
            def specialize(m,nt):
                data={}
                for (i,rr,j,x),v in m.to_dict().items():
                    assert rr==x==0 and j<=nt
                    k=i+(nt-j if not anchor else 0)
                    s=xi if not anchor else xi*pow(2,-1,p)%p
                    data[k]=(data.get(k,0)+int(v)*pow(s,j,p))%p
                return flint.nmod_poly([data.get(i,0) for i in range(max(data)+1)],p)
            ax=[specialize(m,dt) for m,dt in ns];v=specialize(n,125)
            if anchor:assert v.degree()==149 and v[0]
            else:assert v.degree()==265 and v[55] and not v.truncate(55);v=v//X**55
            assert ax[0].gcd(ax[1]).gcd(v).degree()==0
            print(tip,('xi=2t' if anchor else 'xi=zt'),'saturated three-way gcd 1; old z guard degree',v.degree())
    print('active unmarked sharing excluded; exactly seven distinct early cleans on the specified (2,3) chart')
if __name__=='__main__':main()
