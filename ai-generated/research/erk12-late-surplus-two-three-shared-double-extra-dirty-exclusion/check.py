#!/usr/bin/env python3
"""Exact degree/valuation before prime reduction of the other original projection."""
import importlib.util
from pathlib import Path
from fractions import Fraction as Q
from functools import reduce
from math import gcd,factorial,lcm
import flint
D5=lambda x:132*x**5-330*x**4+300*x**3-120*x**2+20*x-1
D4=lambda x:66*x**4-132*x**3+84*x*x-18*x+1
def pri(a):
    cf=reduce(gcd,(abs(int(v)) for v in a.to_dict().values()))
    return a//cf
def form(mode,dat):
 ctx=flint.fmpz_mpoly_ctx.get(('z','r','t','e'),'lex');z,r,t,e=ctx.gens()
 if mode=='half':N=1;De=2
 else:N=e;De=1
 h=D4(e)
 # At a nonmonic quartic use exact rational pseudo-reduction only outside this constructor.
 S=(z*t*De-N)*z*z*(3*z*z-15*z+20)*D5(2*t)+8*(N-2*t*De)*D5(z*t)
 S=S//(z-2)
 if mode=='half':
    S=pri(S//(2*t*De-N))
 else:
    # multivariate synthetic division in t over ZZ[e,z] (leading scalar 2), with quotient scaled by 2^6
    old=S;qq=ctx.constant(0)
    for k in range(6,0,-1):
        coeff=ctx.from_dict({(m[0],0,0,m[3]):int(v) for m,v in S.to_dict().items() if m[2]==k})
        qq=2*qq+coeff*t**(k-1)
        S=2*S-coeff*t**(k-1)*(2*t-e)
    rem=S
    assert 2**6*old==(2*t-e)*qq+rem
    assert rem.degrees()[2]==0
    assert rem.resultant(h,'e').is_zero()
    S=pri(qq)
 def mono(n,i):return Q(factorial(n)*factorial(i),factorial(n+i+1))
 B=[ctx.constant(1)]
 for q in [0,2*t,z*t,r*t]:
    aa=[ctx.constant(0)]*(len(B)+1)
    for i,v in enumerate(B):aa[i]-=q*v;aa[i+1]+=v
    B=aa
 den=lcm(*[mono(n,i).denominator for i in range(7) for n in [2,3,4,5]])
 def m(n,i):return sum((int(den*mono(n,i+k))*v for k,v in enumerate(B)),ctx.constant(0))
 da=De-N;db=2*De
 mat=[[db**(j-2)*m(j,i)-cs*da**(j-2)*m(2,i) for i in range(3)] for j,cs in [(3,3),(4,8),(5,20)]]
 a,b,c=mat[0];d,f,g=mat[1];j,k,l=mat[2]
 K=pri(a*(f*l-g*k)-b*(d*l-g*j)+c*(d*k-f*j))
 fr=ctx.from_dict(dat['fr']);R3=ctx.from_dict(dat['R3'])
 return ctx,z,r,t,e,S,K,fr,R3

def characteristic_zero_quartic(S,N1,ctx):
    # Generic values of e are for interpolation only. They need not be shared roots.
    nc=1+S.degrees()[0]*N1.degrees()[3]+N1.degrees()[0]*S.degrees()[3]
    assert nc==169
    data=[S.to_dict(),N1.to_dict()]; nodes=[]; low=[]
    for j in range(1,nc+24):
        def at(pol):
            d={}
            for m,b in pol.items():
                k=(m[0],0,m[2],0);d[k]=d.get(k,0)+int(b)*j**m[3]
            return ctx.from_dict(d)
        a,b=map(at,data)
        if (a.degrees()[0],b.degrees()[0])!=(4,24):continue
        v=a.resultant(b,'z'); assert v.degrees()[2]<=222
        w=v.to_dict();nodes.append(j);low.append([flint.fmpq(w.get((0,0,k,0),0)) for k in range(25)])
        if len(nodes)==nc:break
    assert len(nodes)==nc
    # Newton interpolation of each of the 25 low coefficients in Q[e]/D4.
    fq=flint.fmpq_poly; X=fq([0,1]); h=D4(X); bas=fq([1]); out=[fq() for _ in range(25)]
    for j in range(nc):
        for k in range(25):
            if low[0][k]:out[k]+=bas*low[0][k]
        if j+1<nc:
            low=[[(a-b)/(nodes[i+j+1]-nodes[i]) for a,b in zip(low[i+1],low[i])] for i in range(len(low)-1)]
            bas=bas*(X-nodes[j])%h
    assert not any(out[:24]) and out[24]
    print('quartic characteristic zero: 169 ordinary integer evaluations bound t degree by 222; t^0..t^23 exactly zero modulo D4, t^24 nonzero')

def local(mode,p,c,S,N1,N2):
    cc=flint.nmod_mpoly_ctx.get(('z','r','t','e'),p,'lex')
    def at(poly):
        d={}
        for m,v in poly.to_dict().items():
            k=(*m[:3],0);d[k]=(d.get(k,0)+int(v)*pow(c,m[3],p))%p
        return cc.from_dict(d)
    a,b,w=map(at,[S,N1,N2])
    assert [u.degrees() for u in [a,b,w]]==[(4,0,5,0),(24,0,45,0),(195,0,125,0)]
    def uni(m):
        z=m.to_dict()
        assert all(k[0]==k[1]==k[3]==0 for k in z)
        return flint.nmod_poly([int(z.get((0,0,i,0),0)) for i in range(m.degrees()[2]+1)],p)
    U,V=uni(a.resultant(b,'z')),uni(a.resultant(w,'z'))
    j=25 if mode=='half' else 24;X=flint.nmod_poly([0,1],p)
    assert U.degree()==222 and U[j] and all(not U[i] for i in range(j))
    assert V.degree()==1069 and U.gcd(V)==X**j
    assert (U//(X**j)).gcd(V).degree()==0
    print(mode,'prime',p,'xi',c,'actual z degrees 4,24,195; U,V degrees 222,1069; gcd=t^'+str(j)+'; saturated gcd 1')

def main():
    target=Path(__file__).resolve().parent.parent/'erk12-late-surplus-two-three-z3-row-rank'/'check.py'
    spec=importlib.util.spec_from_file_location('source',target);old=importlib.util.module_from_spec(spec);spec.loader.exec_module(old);dat=old.original_polynomials()
    X=flint.fmpz_poly([0,1]); assert D5(X)==(2*X-1)*D4(X)
    assert len(D4(X).factor()[1])==1 and D4(X).factor()[1][0][0].degree()==4
    h=flint.nmod_poly([1,-18,84,-132,66],109);assert not h(71) and h.derivative()(71)
    print('extra-dirty shared double: xi!=0, z!=2, 2t!=xi; fixed nonzero root = midpoint or irreducible quartic')
    N2=None
    for mode,p,c in [('half',107,54),('quartic',109,71)]:
        ctx,z,r,t,e,S,K,fr,R3=form(mode,dat)
        assert K.degrees()[:3]==(3,3,9) and S.degrees()[:3]==(4,0,5)
        N1=pri(fr.resultant(K,'r'));assert N1.degrees()[:3]==(24,0,45)
        if N2 is None:N2=pri(fr.resultant(R3,'r'))
        assert N2.degrees()==(195,0,125,0)
        if mode=='half':
            U=pri(S.resultant(N1,'z'));assert U.degrees()==(0,0,222,0) and min(m[2] for m in U.to_dict())==25
            print('midpoint characteristic zero: U has degree 222 and valuation 25 at zero')
        else:characteristic_zero_quartic(S,N1,ctx)
        local(mode,p,c,S,N1,N2)
    print('all five nonzero fixed roots and both possible early dirty/clean orders excluded; active shared double must have an earlier clean')
if __name__=='__main__': main()
