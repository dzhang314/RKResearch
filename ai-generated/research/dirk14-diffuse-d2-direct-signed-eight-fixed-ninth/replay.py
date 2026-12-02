#!/usr/bin/env python3
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from pathlib import Path
import runpy
from flint import arb_mat,ctx

D=Path(__file__).resolve().parents[1]/"dirk14-diffuse-d2-direct-signed-paid-eight"
M=D/"SHA256SUMS"
assert sha256(M.read_bytes()).hexdigest()=="39ac3637edc430c004edf63a02e204a5d36da981a47b441ede0a0fab92bc6145"
for l in M.read_text().splitlines():
    h,f=l.split(maxsplit=1)
    assert sha256((D/f).read_bytes()).hexdigest()==h
with redirect_stdout(StringIO()) as check:
    S=runpy.run_path(str(D/"replay.py"))
assert check.getvalue()==(D/"expected.txt").read_text()
globals().update({k:S[k]for k in ("U","X","I","b","aa","Xall","delta","w","Z6","y","g","T6","lam",
    "nz","solve","small","GG","eta","tau","gt","rv","jr","pv","Qv","Ys","gs","base","target","dot",
    "r6","P","B") if k in S})
ctx.dps=355
# Three literal eighth-to-ninth receiver tests at the fixed signed scalar data.
F6=U["F6"];Uo=(X-I)*(X-b)*(X-aa);F0=Uo*Uo
fun=[F0.derivative(),X*F0.derivative(),F0]
unused=[11,12,13]
M=[[f(Xall[i])for i in unused]for f in fun]
delta=nz(w[7]*(Z6-y**7/7-g*T6(y)/lam(y)))
charge=solve(M,[-delta*f(Xall[7])for f in fun])
for i in range(3):
    small(dot(M[i],charge)+delta*fun[i](Xall[7]))
projected=[]
for idx,zadd in zip(unused,charge):
    x9=Xall[idx]; t=x9/eta
    h=nz(GG[idx])
    donor=[tau,y,t]
    donorG=[gt,g,h]
    N9=[[k*z**j-rv[j](z)for z,k in zip(donor,donorG)]for j in range(3)]
    m9=nz(arb_mat(N9).det())
    p9=solve(N9,[h*(v-q(t))-j(t)for v,q,j in zip(Qv(t),pv,jr)])
    zs=[*Ys,t];gs9=[*gs,h];weights=[*w[:8],w[idx]]
    a9=solve(base,[u-dot(p9,[z**j for z in donor])for j,u in enumerate(target(t,h))])+p9
    D9=r6.integral()(t)+h*sum(r6[j]*a(t)for j,a in enumerate(P))+dot(p9,[F6(t0)for t0 in donor])
    R9=[eta*weights[-1]*v/nz(c)for v,c in zip(a9,weights)]
    for j,v in enumerate(target(t,h)):
        small(dot(R9,[a*z**j for a,z in zip(weights,zs)])/eta-weights[-1]*v)
    small(dot(R9,[a*z**6 for a,z in zip(weights,zs)])/eta-weights[-1]*D9)
    for j,q in enumerate(Qv(t)):
        small(dot(R9,[a*k*z**j for a,k,z in zip(weights,gs9,zs)])/eta-weights[-1]*h*q)
    baseline=t**7/7+h*T6(t)/lam(t)
    res=nz(D9-baseline-zadd/w[idx])
    assert m9>B("100000")
    projected.append(res)
assert B("-991")<projected[0]<B("-990")
assert B("12550")<projected[1]<B("12551")
assert B("109327")<projected[2]<B("109328")
print("Each of the three genuine ninths has a live 3×3 mark square and passes all ten original next-row comparisons.")
print("Independent projected D6 fails strictly on those three physical options: signs [-1, 1, 1].")
print("Fixed old b and final anchor only; no ninth under this projection and no overall order result.")
