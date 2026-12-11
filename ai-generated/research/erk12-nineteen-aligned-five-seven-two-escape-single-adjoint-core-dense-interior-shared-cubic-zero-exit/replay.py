#!/usr/bin/env python3
import flint as F
import sympy as S
h,t,z,y,k,x=S.symbols("h t z y k x")
D=[-1,20,-120,300,-330,132]
def J(X):
 return X*sum(D[j]*sum(X**i*h**(j-1-i) for i in range(j)) for j in range(1,6))
q=3*z*z-15*z+20;T=z**3*q
E=S.Poly(S.expand(16*J(t*z)-T*J(2*t)),z).exquo(S.Poly(t*z*(z-2),z)).as_expr()
As=2*y**3-3*y*y*z-9*y*y+15*y*z+10*y-20*z
Bs=2*y*z-5*y-3*z*z+11*z-10
G1=S.Poly(S.expand(y**3*As*q*J(2*t)-16*z*Bs*J(t*y)),y).exquo(S.Poly(t*y*(y-2),y))
G=S.Poly(G1.as_expr()-(z**3-6*z*z+10*z)*E,y).exquo(S.Poly(y-z,y)).as_expr()
A=(3*z*z-4*z-8)*y*y+(-9*z**3+29*z*z-28*z+20)*y+18*z**3-66*z*z+60*z
L=1-2*k*k;N=4-6*k
Z=F.fmpz_mpoly_ctx.get(["k","h","y"])
def hom(P):
 pp=S.Poly(P,t,h,z,y);d=pp.degree(z)
 v=0
 for (a,b,c,e),g in pp.terms():
    v+=g*k**a*h**(a+b)*N**c*L**(d-c)*y**e
 p=S.Poly(v,k,h,y).clear_denoms()[1].primitive()[1]
 return Z.from_dict({tuple(ks):int(g) for ks,g in p.terms()})
E,G,A=map(hom,[E,G,A])
def zz(P):
 pp=S.Poly(P,k,h,y).primitive()[1]
 return Z.from_dict({tuple(ks):int(g) for ks,g in pp.terms()})
def sat(A,b):
 while True:
  q0,r0=divmod(A,b)
  if r0:return A
  A=q0

assert [a.degrees() for a in [E,G,A]]==[(8,4,0),(14,4,3),(6,0,2)]
R=A.resultant(G,"y")
assert R.degrees()==(43,8,0)
R,rem=divmod(R,zz(L**3*N**2))
assert not rem and R.degrees()==(35,8,0)
print("exact degree-8 echo and degree-35 pair projection after earned homogeneous guard division")
prime=491
P=F.fmpz_mod_poly_ctx(prime)
def sp(f,host):
    data={}
    for (a,b,c),g in f.to_dict().items():
        assert not c
        data[a]=(data.get(a,0)+int(g)*pow(host,b,prime))%prime
    return P([data.get(a,0) for a in range(max(data)+1)])
d0=P(D)
roots=set((int(rr),m) for rr,m in d0.roots())
assert d0.degree()==5 and roots=={(45,1),(232,1),(246,1),(260,1),(447,1)}
for h0,m in sorted(roots):
    a,b=sp(E,h0),sp(R,h0)
    assert a.degree()==8 and b.degree()==35 and a.gcd(b).degree()==0
print("all five simple shared host residues preserve both degrees and have constant gcd")
