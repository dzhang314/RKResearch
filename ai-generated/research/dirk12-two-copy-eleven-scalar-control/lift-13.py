#!/usr/bin/env python3
"""Try the same literal 11-scalar slice over successive 13-power moduli."""
from fractions import Fraction as Q
from pathlib import Path
from math import gcd
import json
F=Path(__file__).with_name('construct-F13.py')
SRC=F.read_text().split("if __name__=='__main__'")[0]
SRC=SRC.replace('from math import prod,comb','from math import prod,comb,gcd')
SRC=SRC.replace('if M[k][j]),None)','if gcd(M[k][j],p)==1),None)')
assert 'gcd(M[k][j],p)' in SRC
rho,s0=4,10
q=rho*rho; A=33*q*q-30*q+5; B=A+2*q; D=11*(3*q-1)**2
S=Q(-(D*s0**3+A-4*q*s0),(-D*s0*s0+A*s0+2*B))
T=Q(A*S-4*q,D); U=Q(-(2*B*S+A),D)
assert s0**3-S*s0*s0+T*s0-U==0
print('exact symmetric body recurrence for rho=4 and first centred value 10:',S,T,U,flush=True)

def table(mod,a,t,u0):
    namespace={}
    exec(compile(SRC.replace('p=13\n',f'p={mod}\n'),str(F),'exec'),namespace)
    p=mod; X=lambda z:(1+z)*pow(2,-1,p)%p
    z,u=X(-rho),X(0)
    h=tuple(X(-r) for r in (s0,t,u0))
    # Keep the literal reverse head chronology (2,10,11) modulo 13.
    hm={i%13:i for i in h}; h=tuple(hm[i] for i in (2,10,11))
    seq=(X(s0),X(t),X(u0),X(rho))
    body=(*seq,u,z)
    grid=(0,1,*h,*body)
    old=namespace['stem'](a,z,u)
    if old is None:return None
    if not (o:=namespace['fit'](grid,body,h,seq,z,u,old)):return None
    return o,namespace,(grid,body,h,z,u)

def val(x,p):
    d=x.denominator;n=x.numerator
    return n*pow(d,-1,p)%p
t0,u0,a0=5,7,4
for k in range(2,7):
    p=13**k; n=p//13
    sigma=val(S-s0,p); pi=val(T-s0*(S-s0),p)
    ts=[t0+n*i for i in range(13) if ((t0+n*i)**2-sigma*(t0+n*i)+pi)%p==0]
    assert len(ts)==1;t=ts[0];u=(sigma-t)%p
    assert u%n==u0
    pairs=[]
    for i in range(13):
        a=a0+n*i
        v=table(p,a,t,u)
        if v is not None:pairs.append((a,v))
    print('modulus',p,'root lifts',t,u,'compatible old lifts',[a for a,_ in pairs],flush=True)
    if len(pairs)!=1:break
    a,((M,w),env,labels)=pairs[0]
    V=env['co_trees'](M,12)
    assert len(V)==7813 and all(d*env['dot'](w,v)%p==1 for _,d,v,_ in V)
    clock=env['mm'](M,[1]*18)
    star=(13*env['dot'](w,[pow(c,12,p) for c in clock])-1)%p
    assert gcd(p,star)==1
    print('all 7813 pass; next bush',star,'unit',flush=True)
    Path(f'two-copy-mod-{p}.json').write_text(json.dumps(dict(p=p,A=M,b=w,order=12,a=a,grid=labels[0]),separators=(',',':'))+'\n')
    a0,t0,u0=a,t,u
