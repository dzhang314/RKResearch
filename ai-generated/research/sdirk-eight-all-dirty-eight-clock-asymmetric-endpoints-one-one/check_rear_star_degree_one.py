#!/usr/bin/env python3
"""Closed full-rank centered rear-star branch with exact degree-one P(s)."""
from rear_star_pure_rank import *
from finite_nested_place import no_d_place
from guarded_coef_field import CoefField,uc,pgcd
from check_other_star_rank import certificate,prim,modulo,proved
from flint import fmpq_poly,nmod_poly
from functools import reduce

def lift(P):
    return C.from_dict({(i,0,k):z for (i,k),z in P.to_dict().items()})
def columns(P):
    tab={}
    for (i,j),c in P.to_dict().items():tab.setdefault(i,{})[j]=c
    return {i:fmpq_poly([D.get(j,0) for j in range(max(D)+1)]) for i,D in tab.items()}
def clip(P,W):
    z={}
    for i,r in columns(P).items():
        for j,c in enumerate((r%W).coeffs()):
            if c:z[i,j]=c
    return C2.from_dict(z)
def high_guard_power(f,rows,true_g):
    p,h0=17,5
    F=nmod_poly([int(c.numerator)*pow(int(c.denominator),-1,p)%p for c in f.coeffs()],p)
    assert F.degree()==f.degree() and not F(h0) and F.derivative()(h0)
    S=[modulo(prim(P),p,h0) for P in rows]
    assert any(s.degree()==deg(P)[1] for s,P in zip(S,rows))
    cap=reduce(lambda a,b:a.gcd(b),S).degree();assert cap==2
    W=columns(true_g);assert set(W)=={0}
    K=CoefField(f);square=W[0]**2
    Z=uc(true_g*true_g,K)
    for P in rows:Z=pgcd(Z,uc(clip(P,square),K),K)
    assert len(Z)-1==cap
    return ('true guard power fills degree cap',p,h0,cap,str(true_g))

if __name__=='__main__':
    so=Path(environ.get('RK_MP_LIB','/tmp/root-hh-flint-multipoint.so'))
    backend=fast_kernel(so) if so.exists() else None
    Delta,adj,E,gu,D,*_=prepare()
    P=pure(Delta,adj);rows=dict(E)
    s0=-P[0]/P[1];A,B=toHU(s0.n),toHU(s0.d)
    guards=gu+[D,toHU(P[1].n),A,B,A-B,A-2*B]
    for i in (0,1):
        v=adj[i][0]+s0*adj[i][1];assert strip(toHU(v.d),guards).is_constant()
        guards.append(toHU(v.n))
    assert all(guards) and all(strip(toHU(p.d),guards).is_constant() for p in P)
    Q2=strip(toHU(P[2].n),guards)
    (x,y),_=reduce_z(rows['X'],A,B)
    (X,Y),_=reduce_z(rows['Z'],A,B)
    projections=[Q2,strip(B*x*x-A*y*y,guards),strip(x*Y-y*X,guards),strip(B*X*X-A*Y*Y,guards)]
    gh=[g for g in guards if not deg(g)[1]]
    H=projection(projections[:3],gh,backend,limit=931)
    assert H.degree()==931
    facts=H.factor()[1]
    assert sorted((f.degree(),k) for f,k in facts)==[(1,75),(3,6),(3,6),(3,7),(4,14),(7,7),(12,6),(12,18),(15,6),(24,6),(43,4)]
    d,h=C.gen(1),C.gen(0)
    source=[('square',lift(B)*(d-(h-1))**2-lift(A))]+E
    for f,k in facts:
        tag=f.degree(),k
        if tag==(12,18):
            answer=high_guard_power(f,projections,guards[7])
        elif tag in ((1,75),(3,7),(4,14)):
            answer=certificate(f,projections,guards)
            assert answer[0] in proved
        else:
            answer=no_d_place(f,projections,source,limit=700)
            assert answer is not None
        print('genuine linear P factor degree/multiplicity',tag,answer,flush=True)
