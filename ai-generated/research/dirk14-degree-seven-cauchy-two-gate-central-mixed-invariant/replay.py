#!/usr/bin/env python3
"""A genuine central old tap pays one nonlinear test and cannot pay the other."""
import contextlib
from hashlib import sha256
import io
from pathlib import Path
from runpy import run_path

path=Path(__file__).resolve().parent.parent/"dirk14-degree-seven-cauchy-two-gate-inverse-jacobi"
assert sha256((path/"SHA256SUMS").read_bytes()).hexdigest()==(
    "1b0785b69a1161f28552a42cfe33bf71cddc03b03e21b502eda610a0f77954c1")
for line in (path/"SHA256SUMS").read_text().splitlines():
    sh,file=line.split("  ")
    assert sha256((path/file).read_bytes()).hexdigest()==sh
buf=io.StringIO()
with contextlib.redirect_stdout(buf):
    old=run_path(str(path/"replay.py"))
assert buf.getvalue()==(path/"expected.txt").read_text()
globals().update({k:v for k,v in old.items()if not k.startswith("__")})
old["phi"].__wrapped__.__globals__["A"]=old["A"]

# Change the genuine central coefficient of the first seven, lifting its old ninth contrast.
C0=CA[:7]
h0seed=h0[:7]
B0=[[x for x in row]+[Z]*(7-len(row))for row in A[:7]]
br0=br[:7]
# Use physical indices rather than floating equality for the cofactor denominators.
V0=[O/nz(prod(C0[i]-C0[j]for j in range(4)if j!=i))for i in range(4)]
Y=[O-x for x in C0[3:]]
U0=[O/nz(prod(Y[i]-Y[j]for j in range(4)if j!=i))for i in range(4)]
delta=dot(V0,h0seed)
e3=[dot(L,[x**3 for x in C0])-x**4/4 for L,x in zip(B0,C0,strict=True)]
ah0=[dot(L,h0seed)for L in B0]
M00=dot(br0,e3)
M01=dot(br0,ah0)
Inv=M01-delta*M00
sl=O/nz(prod(c-r for c in C0[3:]))
theta=-M00/sl
assert bb('.0000975972')<theta<bb('.0000975973')
assert bb('-.002173217')<Inv<bb('-.002173215')
check(dot([U0[i]/(C0[i+3]-r)for i in range(4)],[O]*4)-sl)
T=[row[:] for row in A]
Change=[[Z]*8 for _ in range(8)]
for i in range(4):
    for j in range(4):
        Change[i+3][j]=theta*U0[i]*V0[j]/ww[i+3]
        T[i+3][j]+=Change[i+3][j]
for j in range(8):
    T[8][j]+=dot(eta,[Change[i][j]for i in range(8)])
Aold=A
A=T
phi.__wrapped__.__globals__['A']=A
phi.cache_clear()
UF6=[]
for row,z in zip(A,CA,strict=True):check(sum(row,start=Z)-z)
for n in range(1,9):
    for tr0 in tree["trees"](n):
        ff=phi(tr0)
        model=[x**(n-1)*bb(Q(n,tree["den"](tr0)))for x in CA]
        if n<=6:UF6.append([a-b for a,b in zip(ff,model,strict=True)])
        if n<=7:
            check(dot(ww,ff)-bb(Q(1,tree["den"](tr0))))
            check(ff[8]-model[8]-dot(eta,[a-b for a,b in zip(ff[:8],model[:8],strict=True)]))
        for i in ((0,7,9,10,11)if n<=7 else (0,7)):check(ff[i]-model[i])
rk,ii,_,_=form(UF6,k=4)
assert rk==4
Z4=[UF6[j]for j in ii[:4]]
assert form([[x**j for x in Cphys]for j in range(8)]+Z4,k=12)[0]==12
for v in Z4:
    for K0 in BB:check(dot(K0,v[:9]))
nh=[dot(L,[x*x for x in CA])-c**3/3 for L,c in zip(A,CA,strict=True)]
for x,y in zip(nh,h0,strict=True):check(x-y)
na=[dot(L,h0)for L in A]
n3=[dot(L,[x**3 for x in CA])-c**4/4 for L,c in zip(A,CA,strict=True)]
check(dot(br0,n3))
check(dot(br0,na)-Inv)
check(dot(br0,na)-delta*dot(br0,n3)-Inv)
hd3=[x*y for x,y in zip(nh,n3,strict=True)]
hah=[x*y for x,y in zip(nh,na,strict=True)]
check(dot(nu,hd3))
Aref=dot(nu,hah)
assert bb('-.002482767')<Aref<bb('-.002482766')
cp=mu*(16-120*r+240*r*r-140*r**3)
assert nz(cp)
check(Aref+cp*Inv)
print('Actual central tap pays hD3 exactly, with strict unchanged invariant and unpayable hAh.')
for f in ([x**6 for x in CA],[x**3*y for x,y in zip(CA,h0,strict=True)]):
    dA=[dot(L,f)-dot(J,f)for L,J in zip(A,Aold,strict=True)]
    for Q0 in BB:check(dot(Q0,dA[:9]))
    for i in (9,10,11):check(dA[i])
print("All 200 genuine old profiles replay after the one-paid theta change; both prior print gates unchanged.")
