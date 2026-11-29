#!/usr/bin/env python3
"""ERK11 dormant-8 nonconstant first pool. Rebuild from source, python-flint 0.9.0."""
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import hashlib
import flint
from time import monotonic

# Reuse the published exact width/model and elementary eliminant routines. No
# precomputed polynomials, numerical roots, or projection fixtures are loaded.
path = Path(__file__).resolve().parents[1] / 'erk11-q10-dormant8-calibrated-carrier-clock' / 'replay_erk11_dormant8_calibrated_carrier_clock.py'
spec = spec_from_file_location('erk11_calibrated', path)
u = module_from_spec(spec)
spec.loader.exec_module(u)
F=flint.fmpq
P=flint.fmpq_poly

def setup():
    I,M,Ts,D,G,Pi,q,LP,RP=u.core()
    A,B=LP[1],RP[1]
    assert A.degrees()==(51,41) and B.degrees()==(47,43)
    assert A.gcd(B).total_degree()==0
    print('two primitive anchored first-pool slopes', A.degrees(),B.degrees())
    return A,B,I,G,q

def inventory(A,B):
    a,b=map(u.ints,(A,B))
    p=1152921504606847009
    assert u.native_eval_interpolate(u.as_arrays(a),u.as_arrays(b),p)==u.mpoly_result(a,b,p)
    n=u.norm(A,B,'constant first pool',cap=1800)
    assert n.degree()==4042
    scalar,fs=n.factor()
    rebuilt=flint.fmpz_poly([scalar])
    for f,m in fs:rebuilt*=f**m
    assert n==rebuilt
    return fs

def verify(A,B,I,G,q,fs):
    H,S,zD,zN,Dh,r0,r1,l0,l1,AR,AL,_,_=I
    # Use the *monic* exact coefficient field; use primitive integral reductions
    # only for the local root derivative printed below. Both normalizations
    # are full-degree units at every selected place.
    def key(f,m):
        d=f.degree()
        return (d,m,F(f[d-1],f[d]) if d in (4,12) and m==2 else F(0))
    fields={key(f,m):f for f,m in fs}
    short=[
      ((4,2,F(-2)),None,'none',0,(40,41),(23,4),(40,41)),
      ((4,2,F(-8,5)),u.bb,'b',2,(41,43),(17,16),(39,43)),
      ((12,2,F(-1442,275)),S,'S',1,(41,43),(29,19),(40,43)),
      ((12,2,F(-1244,275)),G[4],'J0',1,(41,43),(37,7),(40,43)),
      ((15,2,F(0)),S-u.aa*H,'S-aH',1,(41,43),(23,18),(40,43)),
      ((11,3,F(0)),None,'none',0,(39,42),(41,36),(39,42)),
      ((12,12,F(0)),zD,'zD',3,(41,43),(23,8),(38,43)),
      ((8,169,F(0)),H,'H',13,(41,43),(17,8),(28,42))]
    other={(1,144,F(0)),(57,9,F(0)),(1762,1,F(0))}
    assert len(fs)==len(fields)==11 and set(fields)==other|{row[0] for row in short}
    assert fields[(1,144,F(0))]==flint.fmpz_poly([0,1])
    print('factorization (degree,multiplicity,tag)', sorted(fields),flush=True)
    for k,guard,name,t,ex,(p,a),md in short:
        z=fields[k];f=u.monic(P(z.coeffs()))
        assert flint.fmpz(p).is_prime() and int(z[z.degree()])%p
        K=flint.fmpz_mod_poly_ctx(p);fr=K([int(c%p) for c in z.coeffs()])
        x=K([a])[0]
        assert fr.degree()==f.degree() and fr(x)==0 and fr.derivative()(x)!=0
        own,_,gg=u.number_field(f)
        U,V=map(own,(A,B))
        assert (len(U)-1,len(V)-1)==ex
        X,j=(U,[]) if guard is None else u.powerset_saturate(U,own(guard),f,gg)
        assert j==[1]*t
        Xp,Yp=u.cf_spec(X,K,x,p),u.cf_spec(V,K,x,p)
        assert Xp.degree()==len(X)-1 and (Xp.degree(),Yp.degree())==md
        assert Xp.gcd(Yp).degree()==0
        print('small',k,'exact b-degrees',ex,'divisors',name,t,'place',(p,a,int(fr.derivative()(x))),'reduced b-degrees',md,flush=True)
    cubic=fields[57,9,F(0)];k57=u.monic(P(cubic.coeffs()))
    # All three auxiliary norms use the very same primitive first-slope anchor
    # and the same true, nonzero right derivative pairing r0.
    p,a0,b0=19,10,3
    K,a,b,red,ev,sp=u.residue(p,a0,b0);w=K([-b,1])
    za=K([int(c%p) for c in cubic.coeffs()])
    assert za.degree()==57 and za(a)==0 and za.derivative()(a)!=0
    X,Y,E=map(sp,(A,B,r0))
    assert [f.degree() for f in (X,Y,E)]==[41,43,6]
    assert X.gcd(Y)==w**3 and E.derivative()(b)!=0
    dA=A
    for j,expected in enumerate((768,764,760)):
        qr=u.norm_as_rational(dA,r0,'triple right-geometric-slope transfer: derivative '+str(j))
        assert qr.degree()==expected and (qr%k57).is_zero()
        d=sp(dA)
        assert d.degree()==41-j and d.gcd(E)==w
        dA=dA.derivative('b')
    assert sp(dA)(b)!=0
    print('complete triple disk',(p,a0,b0),'multiplicity 3; derivatives (field, r0, A third)',
            tuple(map(int,(za.derivative()(a),E.derivative()(b),sp(dA)(b)))),flush=True)
    z=fields[1762,1,F(0)];p,a0,b0=17,14,15
    K,a,b,red,ev,sp=u.residue(p,a0,b0);za=K([int(c%p) for c in z.coeffs()])
    assert za.degree()==1762 and za(a)==0 and za.derivative()(a)!=0
    X,Y=map(sp,(A,B))
    assert (X.degree(),Y.degree())==(41,43) and X.gcd(Y)==K([-b,1])
    Q=K([ev(v) for v in q]);assert list(map(int,Q.coeffs()))==[9,15,15,11,2]
    print('complete regular disk',(p,a0,b0),'derivatives (field, A, B)',
          tuple(map(int,(za.derivative()(a),X.derivative()(b),Y.derivative()(b)))),flush=True)
    ordinary(K,a,b,Q)
def ordinary(K,a,b,Q):
    # Literal width chart. Invert no individual ordinary pair weight and
    # no slope of the affine first-pool line (it is zero at this place).
    X=K.gen();Y=1-X;d=1-b;ze=K([0])[0]
    _,_,(s,z,rho,eta,D8,AL,AR,l0,l1,r0,r1,_,_,sm)=u.model(K,a,b)
    def calc(w,s0,s1,F):
        U,W,T,A,B=u.inv_shape(K,w,(s0,s1),F)
        assert B!=0; tau=A/B
        P=w*(U+(X-w/2)*(T*tau-W))
        h=-2*(X-w/2)*(w*s0-(s0-s1)*X+tau*X*(X-w))/(w*w*s0)
        return P,h
    P,hL=calc(a,l0,l1,Q);PR,hR=calc(b,r0,r1,Q(Y));PR,hR=PR(Y),hR(Y)
    assert P.degree()==PR.degree()==0
    kap=P(z)/PR(z);assert kap!=0 and P==kap*PR
    xl=Q(0)-(Q(0)+l0*Q(a)/l1)*X/a;xr=Q(1)-(Q(1)+r0*Q(d)/r1)*Y/b
    fl=X*X*(a-X)/a;fr=Y*Y*(X-d)/(b*kap)
    assert Q-P*fl==xl*hL and Q-P*fr==xr*hR
    E=xl*xr;U=(E(z)/P(z)*(X-s)-E(s)/P(s)*(X-z))/(z-s)
    lam=E[2]-P[1]*U[1];assert E-P*U==lam*(X-s)*(X-z)
    gam=sm*Q(z)/(a*b*kap*E(z));O=X*(X-1)*(X-a)*(X-d)
    def it(f):return sum((f[i]/(i+1) for i in range(f.degree()+1)),ze)
    assert rho*Q(s)==-it(O*Q) and rho==-O(s)/D8
    out=[]
    for x,f in [(a,-a*a/2),(d,-b*b/(2*kap))]:
        o,r=divmod(O,X-x);assert r.is_zero()
        v=it(o*Q)-rho*Q(s)/(x-s)
        t=Q(x)-f*P(x);h=hL(x)*hR(x)*(x-s)*(x-z);m=f*v/(x*(x-1))
        n=gam*P(x)*t+m*h;tt=m*Q(x)*t
        out.append(tuple(map(int,(n,tt,lam*n-tt))))
    extra=tuple(map(int,(kap,lam,gam,s,z,eta,rho,D8)))
    assert extra==(10,15,8,2,8,16,13,6)
    assert out==[(6,10,12),(4,15,11)]
    print('true common constant pools',P,PR,'(conversion,lambda,Gamma,s,z,eta,rho,D8)',extra,
          'ordinary (N,T,residual)',out,flush=True)

def main():
    tick=monotonic()
    assert flint.__version__=='0.9.0'
    print('base width replay sha256',hashlib.sha256(path.read_bytes()).hexdigest(),flush=True)
    A,B,I,G,q=setup();fs=inventory(A,B);verify(A,B,I,G,q,fs)
    print('Every constant-P field excluded; elapsed %.1f s'%(monotonic()-tick),flush=True)
if __name__=='__main__':main()
