from pathlib import Path
from hashlib import sha256
from contextlib import redirect_stdout
from io import StringIO
base=Path(__file__).resolve().parent.parent
pins=[["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-zero-two-slope-thirty-seven-pole-rows","b07a0577c477bdafe55280f9c7f07d2aeb2d57819e15f9c728cea30bcac87215"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-zero-two-tangent","021f3c1e2b92d1c71095bd12aa09e3149557c9cf7a5c1b5e6ede0a365e86a9ca"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-symmetric-regular-f-projection","119adf2f561c9b4b84dd8f04d3d5bcd20b064dcd337bbe7a98138b16cc4a22e2"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-generic-finite-scales","7452359a978a0ffa796766fa828603f42c67e7065e08f25fd7b9268b2109e5d9"]]
for name,d in pins:
    assert sha256((base/name/'SHA256SUMS').read_bytes()).hexdigest()==d
f=base/pins[0][0]/'replay.py'
assert sha256(f.read_bytes()).hexdigest()=='abbba69d8cb95741d619e3d6de06f5f5b93d42de561117c778e75c7fbedbab04'
D={'__file__':str(f)}
buf=StringIO()
with redirect_stdout(buf):
    exec(compile(f.read_text(),str(f),'exec'),D)
assert buf.getvalue()==(f.parent/'replay.expected.txt').read_text()
S,K,C,x,reb,pars=(D[j]for j in ('S','K','C','x','reb','pars'))
fit=C.fit0(lambda x,v,w:w)
g=C.rem(C.WT-S['dot'](fit,C.bb(x,C.VT)),C.T)
oldratio=C.rem(g*C.inv2(reb,C.T),C.T)
assert reb==C.R(-10*K.one/9) and g==(2*x+8)/9 and oldratio==-(x+4)/5
print('actual old W residual and its weighted affine ratio',g,oldratio,flush=True)
k,Eu=pars
uu=Eu/C.ell[2]
assert k==K(-4) and uu==K(36)
A=C.R0+k*(C.R1+3*x*C.m/2)+uu*(C.BB[2]-oldratio*(x-2)*C.D/12)
B=-3*k*x*C.P/2+uu*(C.AA[2]+oldratio*(x-2)*C.N/12)
assert 5*A==-46*x**3+78*x*x+198*x-380
assert 5*B==-9*x**6+54*x**5-90*x**4+8*x+192
assert A.degree()==3 and B.degree()==6 and B[6,]==-9*K.one/5
print('integral finite monic square coefficients 5A,5B',5*A,5*B,flush=True)

j,e,pi=C.Q[0,],-C.Q[1,],C.T[0,]
chi=1-3*j/(2*pi)
gma=20-8*e+3*j
zeta=C.hsafe[1,]
Lc=(4*zeta*(x-2)+gma+2-e-4*chi*(x-1))/5
Fh=C.H0(x)-3*C.d5(K.zero)*(-K.one/3)*C.f(x)
a=4*Fh[3,]/C.d5(K.zero)
assert Fh==(x-2)*C.Q and a==K(-4) and Lc==3*(x-1)
J=a*(x-2)*(x-1)*C.Q
assert C.N-C.f(x)*C.D==J
I=3*j*C.T+pi*C.D*Lc
H=C.f(x)*I+pi*Lc*J
assert I==4*(x-2)**2 and H==-4*(x-2)
print('finite original Dg,Hg and degree-two leader',I,H,I[2,],flush=True)

L=H*H-A*H*I-B*I*I
T=C.quo(L,(x-1)*C.Q*C.T)
Y=x-1
Q3=3*Y**3-6*Y*Y-2*Y+10
assert 1+(x-2)*A-(x-2)**2*B==3*(x-1)*C.Q*C.T*Q3/5
assert T==48*(x-2)**2*Q3/5 and L.degree()==10 and T.degree()==5 and T[5,]!=K.zero
assert S['pgcd'](Q3,x*(x-1)*(x-2)*C.Q*C.T)==C.R.one
assert S['pgcd'](Q3,Q3.diff(0))==C.R.one
assert [Q3(K(i))for i in (0,1,2)]==list(map(K,(3,10,5)))
assert C.rem(Q3,C.Q)==4*Y-2 and C.rem(Q3,C.T)==2*Y+2
print('full true old-deflated degree and leader',T.degree(),T[5,],flush=True)
print('retained simple finite off-2 cubic and its old-label gcd',Q3,S['pgcd'](Q3,x*(x-1)*(x-2)*C.Q*C.T),flush=True)
