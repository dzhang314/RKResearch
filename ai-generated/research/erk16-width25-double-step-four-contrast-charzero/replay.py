#!/usr/bin/env python3
"""Exact input bounds and lower panels for the generic contact-factor proof."""
from hashlib import sha256
from pathlib import Path
from runpy import run_path
from flint import fmpq, fmpq_mpoly_ctx, fmpq_poly, nmod_poly

P=103
C=fmpq_mpoly_ctx.get(('u','z','a','x'))
u,z,a,x=C.gens()
Z=C.constant(0)
X=fmpq_poly([0,1])
inv=lambda k:fmpq(1,k)

def jac(n):
    f=(X*(1-X))**(n+1)
    for _ in range(n):
        f=f.derivative()
    g,d=divmod(f,X*(1-X))
    assert d==0
    return g/g[n]

A,B=jac(6),jac(7)
assert A.gcd(B).degree()==0 and B.gcd(B.derivative()).degree()==0
assert B(0) and B(1)
def ev(f,v):
    return sum((c*v**i for i,c in enumerate(f)),Z)

def exact(f,g):
    q,r=divmod(f,g)
    assert r==0
    return q

Au,Az,Bu,Bz=ev(A,u),ev(A,z),ev(B,u),ev(B,z)
mu=exact(u*Bu*Az-z*Au*Bz,z-u)
nu=exact(Au*Bz-Bu*Az,z-u)

def coeff(f):
    d=[{} for _ in range(f.degrees()[3]+1)]
    for (iu,iz,ia,ix),c in f.to_dict().items():
        d[ix][(iu,iz,ia,0)]=c
    return [C.from_dict(s) for s in d]

def inputs(F,W,spill):
    Va=W.compose(u,z,a,a)
    q=exact(W-Va,x-a)
    qk=coeff(q)
    def left(t,n):
        return sum((v*t**(k+n+1)*inv(k+n+1) for k,v in enumerate(qk)),Z)
    def right(t,n):
        return sum((v*((1-t**(k+n+1))*inv(k+n+1)
                      -(1-t**(k+n+2))*inv(k+n+2)) for k,v in enumerate(qk)),Z)
    L0,R0=left(u,1),right(z,0)
    if not spill:
        return Va,[L0,R0]
    Fk=coeff(F)
    beta=lambda k:inv((k+2)*(k+3))
    def eta(t):
        return sum((v*sum((t**(i-1-j)*beta(j) for j in range(i)),Z)
                    for i,v in enumerate(Fk)),Z)
    for j in range(6):
        assert sum((v*beta(i+j) for i,v in enumerate(Fk)),Z)==0
    Lu,La=left(u,2)-u*left(u,1),left(a,2)-u*left(a,1)
    Rz,Ra=z*right(z,0)-right(z,1),z*right(a,0)-right(a,1)
    return Va,[L0,R0,u*eta(a)*La-a*eta(u)*Lu,(1-z)*eta(a)*Ra-(1-a)*eta(z)*Rz]

def values(f):
    assert all(c.denom()%P!=0 for c in f.coeffs())
    return [int(c.numer()%P)*pow(int(c.denom()%P),-1,P)%P for c in f]

def degree_eight_bounds():
    F=Bu*Bz*ev(A,x)+(mu+x*nu)*ev(B,x)
    W=exact(F,(x-u)*(x-z))
    wk=coeff(W)
    assert wk[6]==nu and (wk[5]-mu)%nu==0
    assert nu.gcd(mu).is_constant() and nu.gcd(u*z*(u-1)*(z-1)*(u-z)).is_constant()
    Va,eq=inputs(F,W,True)
    polys=[nu,Va,*eq]
    assert [f.degrees() for f in polys]==[(6,6,0,0),(6,6,6,0),
        (13,6,5,0),(6,13,5,0),(15,13,15,0),(13,15,15,0)]
    assert all(c.denom()%P!=0 for f in polys for c in f.coeffs())
    print('exact degree-eight raw input supports, top-two guards and six moments PASS',
          flush=True)
    for i,f in enumerate(eq[:2]):
        R=Va.resultant(f,'a')
        cut=nu**6*(u**12 if i==0 else (z-1)**12)
        Q=exact(R,cut)
        assert Q.degrees()[:2]==((60,30) if i==0 else (30,60))
        assert all(c.denom()%P!=0 for c in Q.coeffs())
    print('exact two outer middle-eliminants (60,30)/(30,60) and unit denominators',
          flush=True)

def refl(f,j):
    d=f.degrees()[j]
    arr=[fmpq(0)]*(d+1)
    for e,c in f.to_dict().items():
        assert all(int(k)==0 for i,k in enumerate(e) if i!=j)
        arr[int(e[j])]=c
    return fmpq_poly(arr)

def degree_seven_exact():
    F=Au*ev(B,x)-Bu*ev(A,x)
    U=exact(F,x-u)
    Uz=U.compose(u,z,a,z)
    assert Uz==nu
    W=exact(U-Uz,x-z)
    Va,eq=inputs(F,W,False)
    projections=[]
    for j,f in enumerate(eq):
        raw=Va.resultant(f,'a')
        cut=Au**5*(u**10 if j==0 else (z-1)**10)
        G=exact(raw,cut)
        assert G.degrees()[:2]==((44,20) if j==0 else (24,20))
        val=refl(nu.resultant(G,'u'),1)
        r=nmod_poly(values(val),P)
        assert val.degree()==r.degree()==240
        projections.append(r)
    assert projections[0].gcd(projections[1]).is_one()
    print('exact degree-seven two projections 240/240, reduction preserves degree, gcd 1',
          flush=True)

def modular_certificate():
    source=Path(__file__).resolve().parent.parent/"erk16-width25-double-step-four-contrast-103"/"replay.py"
    sha=sha256(source.read_bytes()).hexdigest()
    assert sha=="6dbc3ee67f89ca848ede459d286648c89f181c9bdde02641c2fa9706c3324468"
    M=run_path(str(source))
    U,V,A,X=(M[j] for j in ('u','z','a','x'))
    Au,Bu,Bz,MU,NU=(M[j] for j in ('Au','Bu','Bz','mu','nu'))
    A7,B7=M['A'],M['B']
    F=Bu*Bz*M['ev'](A7,X)+(MU+X*NU)*M['ev'](B7,X)
    W=M['exact'](F,(X-U)*(X-V))
    Va,eq=M['inputs'](F,W,True)
    cuts=(U**12*NU**6,(V-1)**12*NU**6,U**6*NU**15,(V-1)**6*NU**15)
    G=[M['exact'](Va.resultant(f,'a'),d) for f,d in zip(eq,cuts)]
    assert [g.degrees()[:2] for g in G]==[(60,30),(30,60),(84,78),(78,84)]
    for axis,T in (('z',U),('u',V)):
        rs=[G[0].resultant(f,axis) for f in G[1:]]
        deg=max(rs[0].degrees())
        g=rs[0].gcd(rs[1]).gcd(rs[2])
        assert deg==4500 and g==M['ev'](B7,T)**150
        print(axis,'outer projection leading degree',deg,'gcd exactly J7^150',
              flush=True)
    M['special_fibres'](6,A7)
    M['special_fibres'](7,B7)

if __name__=='__main__':
    degree_eight_bounds()
    degree_seven_exact()
    modular_certificate()
