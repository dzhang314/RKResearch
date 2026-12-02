#!/usr/bin/env python3
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from pathlib import Path
import runpy
from flint import arb_poly,arb_mat,ctx

D=Path(__file__).resolve().parents[1]/"dirk14-diffuse-d2-direct-signed-oriented-eight"
M=D/"SHA256SUMS"
assert sha256(M.read_bytes()).hexdigest()=="faa7caead35b4105fd51cf88e8cbd5dd471df3fcaa1e5199c25535f14f1d382a"
for l in M.read_text().splitlines():
    h,f=l.split(maxsplit=1)
    assert sha256((D/f).read_bytes()).hexdigest()==h
with redirect_stdout(StringIO()) as check:
    S=runpy.run_path(str(D/"replay.py"))
assert check.getvalue()==(D/"expected.txt").read_text()
for q in ("mj","solve","J5","J6","a","b","U","X","small","mom","Xall","eta","GG","lam","Ys","A6","dot",
          "Z6","y","T6","w","s","target","Qv","tau","gt","g","rv","pv","jr","base","out6","I","B","nz","gs"):
    globals()[q]=S[q]
ctx.dps=355
def small(t):assert 0 in t and abs(t)<B("1e-7"),t

J7=mj(7)
c5,c6=solve([[J5(x),J6(x)]for x in (a,b)],[-J7(x)for x in (a,b)])
pp,pr=U["divmon"](J7+c6*J6+c5*J5,(X-a)*(X-b))
pp*=X
for t in pr:small(t)
F=((X-1)*(X-b)*(X-a))**2
small(mom(pp.integral()*F))
region=[*range(8),11,12,13]
ysall=[x/eta for x in Xall]
h=[z/lam(y)for z,y in zip(GG,ysall)]
p4=arb_poly.interpolate(Ys[1:6],[pp(Xall[i])/nz(h[i])for i in range(1,6)])
for i in region:small(pp(Xall[i])-h[i]*p4(ysall[i]))
Uprime=[F.derivative(),X*F.derivative(),F]
Mat=[[u(Xall[i])for i in (11,12,13)]for u in Uprime]
def quotient0(q):return arb_poly.interpolate(Ys[1:7],
    [dot(A6[i],q[:i+1])/nz(h[i])for i in range(1,7)])
in0=h;in4=[z*y**4 for z,y in zip(h,ysall)]
p0=quotient0(in0);p4b=quotient0(in4)
bases=[T6,p0,p4b]
actual8=[Z6-y**7/7,dot(A6[7],in0[:8]),dot(A6[7],in4[:8])]
gal=[[z*pol(y)for z,y in zip(h,ysall)]for pol in bases]
for x,pal in zip(actual8,gal):
    q8=w[7]*(x-pal[7])
    z=solve(Mat,[-q8*u(Xall[7])for u in Uprime])
    for j,d in zip((11,12,13),z):pal[j]+=d/w[j]
    pal[7]=x
    for u in Uprime:small(sum(w[j]*u(Xall[j])*pal[j]for j in region))
c4=p4[4];c2=p4[3]/s;c1=(p4[2]-c2)/s;c0=(p4[1]-c1)/s;ch=p4[0]-c0
for i in region:
    t=ysall[i]
    ls=target(t,GG[i])+[t**7/7+gal[0][i]]
    lhs=sum(pp[j]*eta**j*u for j,u in enumerate(ls))
    rhs=GG[i]*dot(Qv(t),[c0,c1,c2])+ch*gal[1][i]+c4*gal[2][i]
    small(lhs-rhs)
print("All three preanchor projected target arrays and their unique original paired input compatibility.")
errs=[]
# Actual next original row on each candidate receiver, then the two independent high debts.
for ix in (11,12,13):
    t=ysall[ix];h9=GG[ix]
    donor=[tau,y,t]
    gh=[gt,g,h9]
    M9=[[a*t**j-rv[j](t)for a,t in zip(gh,donor)]for j in range(3)]
    p9=solve(M9,[h9*(v-p(t))-j(t)for v,p,j in zip(Qv(t),pv,jr)])
    A9=solve(base,[v-dot(p9,[a**j for a in donor])for j,v in enumerate(target(t,h9))])+p9
    ww=[*w[:8],w[ix]]
    zz=[*Ys,t];gg=[*gs,h9]
    raw=[eta*ww[-1]*u/nz(v)for u,v in zip(A9,ww)]
    for j,v in enumerate(target(t,h9)):
        small(dot(raw,[a*z**j for a,z in zip(ww,zz)])/eta-ww[-1]*v)
    small(dot(raw,[a*z**6 for a,z in zip(ww,zz)])/eta-ww[-1]*out6(t,h9,p9,donor))
    for j,v in enumerate(Qv(t)):
        small(dot(raw,[a*g*z**j for a,g,z in zip(ww,gg,zz)])/eta-ww[-1]*h9*v)
    assert arb_mat(M9).det()<B("-12000")
    R9=out6(t,h9,p9,donor)-t**7/7-gal[0][ix]
    D1=dot(A9,[*in0[:8],in0[ix]])-gal[1][ix]
    D4=dot(A9,[*in4[:8],in4[ix]])-gal[2][ix]
    small(pp[6]*eta**6*R9-ch*D1-c4*D4)
    errs.append((D1,D4,R9))
box=[(("-1.85","-1.84"),("-3.07","-3.05"),("22.21","22.22")),
     (("-208.4","-208.3"),("-314.8","-314.7"),("-1513","-1512")),
     (("-582.2","-582.1"),("-852.4","-852.3"),("-7658","-7657"))]
for es,bb in zip(errs,box):
    for e,(l,r) in zip(es,bb):assert B(l)<e<B(r)
print("Three literal ninths, all original ten next-row comparisons; two strict high projected debts at each.")
print("Fixed oriented eight only. No projected ninth, full restore or ordinary order result.")
