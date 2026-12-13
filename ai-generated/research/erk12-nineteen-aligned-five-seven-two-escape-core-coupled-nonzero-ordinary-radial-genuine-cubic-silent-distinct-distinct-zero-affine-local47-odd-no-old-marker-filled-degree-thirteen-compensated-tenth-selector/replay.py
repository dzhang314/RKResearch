from hashlib import sha256
from pathlib import Path

base=Path(__file__).resolve().parent.parent
source=base/'erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-odd-no-old-marker-filled-degree-thirteen-ell-plus-pole-compensation'
prior=base/'erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-odd-no-old-marker-filled-degree-thirteen-true-tenth-selector'
assert sha256((source/'SHA256SUMS').read_bytes()).hexdigest()=='6933d2e8e9f547df064a40f29b67eb65965b0b691d6e8b14cc99db375bcdf8a4'
assert sha256((prior/'SHA256SUMS').read_bytes()).hexdigest()=='1c3870400db793fe694d35eec3a60424a4d5e0ef5de6800e6cb7dbec598d2fd6'
old=prior/'replay.py'
original=old.read_bytes()
assert sha256(original).hexdigest()=='1972c91595aa7f71c94627700b321b15cb0917d7ee1d516ca33a581614e9bf2c'
fence='\nlplus=R(Q2*inv('
text=original.decode()
assert text.count(fence)==1
prefix=text.split(fence,1)[0]
assert prefix.rstrip().endswith("chi=R(1-3*j*inv(2*pi,'late product 2pi'))")
body=r'''delta_l = R(2*zeta-c(2,3)*chi-3*e+c(3,2)*j+c(14,3))
u = R(delta_l*inv(Q2,'reciprocal ell-plus Q(2)'))
if u != U(0):
    print('OPEN fixed field does not have the required ell-plus pole',flush=True)
    raise SystemExit(0)
T=X**2-X*R(2+xi*pi)+pi
f=X**2*(2-X)
S0=(X-1)*Q
J1=(X-r)*a
Jc=J1*inv(K,'Jc K')
jc=R(K*j)
KV=(14-3*X**2-3*X)*c(1,12)+((X-1)*((3*X-7)*Q2+Q)).exact(X-2)*inv(3*Q2,'3Q2')
Lc=(X-2)*R(c(4,5)*zeta)+R(c(1,5)*(gamma+2-e))-(X-1)*R(c(4,5)*chi)
Dg=T*R(3*j)+D*Lc*pi
Hg=f*Dg+S0*J1*Lc*pi
Mpu=(X-1)*R(c(4,5)*u)-(X-2)
Cpu=2*X*(X-2)*u+12*KV+D*Mpu
Epu=X**2*R(4*inv(Q2,'Ep Q2'))+J1*Mpu
Hpu=f*Cpu+S0*Epu
LBu=(X**2*D*R(4*inv(Q2,'LB Q2'))-(2*X*(X-2)*u+12*KV)*J1).exact(T)
Bu=Epu*R(3*j)+Lc*LBu*pi
assert Dg*Hpu-Cpu*Hg==S0*T*Bu and Bu.degree()<=2
k2=R(-c(1,4)+inv(3*Q2,'KV leading 3Q2'))
assert KV[2]==k2
Bu2=R(3*j*(4*inv(Q2,'B10 leading Q2')+a*(c(4,5)*u-1))+
      c(4,5)*pi*(zeta-chi)*(4*D[1]*inv(Q2,'B10 leading Q2')-a*(2*u+12*k2)))
assert Bu2==Bu[2]

xx=X*R(t)
DP=132*xx**5-330*xx**4+300*xx**3-120*xx**2+20*xx-1
P=DP*R(-4*inv(3*A,'P 3A'))
Nold=f*D+S0*J1
assert (X-2)*Nold==12*P+X**3*(3*X**2-15*X+20)
Sc=S0*K
Zc=XP([beta,zeta])*K
Gc=f*Zc+X*Sc
Ap=(X-2)*(Sc-X*(X-2)*Zc)
Bp=X**2*(3*X**2-15*X+20)
LD=1+X*s
LZ=(Ap*LD+DP*R(2*jc)).exact(Bp)
assert LZ.degree()<=1
H=Gc*LD-Nold*LZ
I=Zc*LD-D*LZ
sigma=H.exact(P)
assert sigma.degree()==0 and I.degree()<=2 and R(H.eval(2)+4*I.eval(2))==U(0)
G10=(X*R(3*j)+Lc*R(pi*ell))*LD-Jc*LZ*R(3*j)
assert G10.degree()<=2 and H*Dg-I*Hg==S0*T*G10*K
print('true compensated leaders',cc(Bu[2]),cc(G10[2]),flush=True)
if Bu[2]==U(0) and G10[2]==U(0):
    print('OPEN both actual quadratic leaders nonunit, possible tenth pole',flush=True)
    raise SystemExit(0)
Cfull=H*Cpu-I*Hpu
assert Cfull.degree()<=7
g=gr(gr(Bu,G10),Cfull)
print('compensated original tenth gcd',format_x(g),'degree',g.degree(),flush=True)
if g.degree()==0:
    print('no actual tenth residue in any extension',flush=True)
elif g.degree()==2:
    disc=R(g[1]*g[1]-4*g[0])
    if disc!=U(0) and power(disc,(p**13-1)//2)==U(p-1):
        print('irreducible quadratic; no actual root in an odd extension',flush=True)
    else:
        print('necessary tenth support only',flush=True)
else:
    print('necessary tenth support only',flush=True)
'''
env={'__file__':str(old)}
exec(compile(prefix+'\n'+body,str(old)+' [paid prefix, compensated continuation]','exec'),env)
