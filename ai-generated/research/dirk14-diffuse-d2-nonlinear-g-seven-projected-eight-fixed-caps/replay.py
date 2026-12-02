#!/usr/bin/env python3
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from pathlib import Path
import runpy,sys
R=Path(__file__).resolve().parents[1]
P=R/"dirk14-diffuse-d2-nonlinear-g-seven-affine-projected-eight"
ms=P/"SHA256SUMS"
assert sha256(ms.read_bytes()).hexdigest()=="2f5a456d15b4ad3ea846ae7902ca35a9ceeb9844e108d046c3a59c7a85c87ab8"
for l in ms.read_text().splitlines():
    a,f=l.split(maxsplit=1);assert sha256((P/f).read_bytes()).hexdigest()==a
sys.path.insert(0,str(P))
with redirect_stdout(StringIO()) as f:U=runpy.run_path(str(P/"replay.py"))
assert f.getvalue()==(P/"expected.txt").read_text()
B,I,Z,X,m,W,rem,b,ff,nz,ap,am,close=[U[z]for z in
    ("B","I","Z","X","m","W","rem","b","ff","nz","arb_poly","arb_mat","close")]
pe,dot,h,t,y8,F6,ww,lv,TB,D6,dd,x8=[U[z]for z in
    ("pe","dot","h","t7","y","F6","ww","lv","TB","P6bar","dd","x8")]
q=[U["U"][x]for x in ("q0","q1","q2")]
A=U["U"]["AB"]
ps=[];ss=[]
assert len(ff)==4;aud=0
for ia,a in enumerate(ff):
    B3=(X-I)*(X-b)*(X-a);F=B3**2
    cols=[rem(X**j*W*(X-a))for j in range(6)]
    M=am([[col[i]for col in cols]for i in range(6)]);nz(M.det())
    c=M.inv()*am([[I],[Z],[Z],[Z],[Z],[Z]])
    ep=ap([c[i,0]for i in range(6)])
    for z in rem(W*(X-a)*ep-1):assert 0 in z and abs(z)<B("1e-22")
    p=X*ep
    z=(p.integral()*F).integral()(I)
    assert abs(z)>B("28")
    ps.append(1 if z>0 else -1)
    # Check the separate projected D6 target and actual low ninth.
    # Earlier source and its actual eighth output are held fixed.
    V=[F.derivative(),X*F.derivative(),F]
    rem3=[(j,x)for j,x in enumerate(ff)if j!=ia]
    E=am([[v(x)for _,x in rem3]for v in V]);nz(E.det())
    c=E.inv()*am([[-dd*v(x8)]for v in V])
    strat=[]
    for j,(i,x) in enumerate(rem3):
        y=x/h
        z6=pe(D6,y)/lv(y)+c[j,0]/nz(ww[10+i])
        zf=dot(F6,[pe(p0,y)/lv(y)for p0 in TB]+[z6])
        sites=[t,y8,y]
        M=am([[I]*3,*[[pe(p0,z)for z in sites]for p0 in q[:2]]]);nz(M.det())
        for z in sites:nz(pe(F6,z))
        r=M.inv()*am([[zf],[pe(A[0],y)/lv(y)],[pe(A[1],y)/lv(y)]])
        tt=[r[i,0]for i in range(3)]
        close(sum(tt,Z)-zf)
        for k in range(2):close(dot(tt,[pe(q[k],z)for z in sites])-pe(A[k],y)/lv(y))
        last=nz(dot(tt,[pe(q[2],z)for z in sites])-pe(A[2],y)/lv(y))
        assert abs(last)>B(".0007")
        strat.append(1 if last>0 else -1);aud+=1
    ss.append(strat)
assert ps==[-1,1,1,1]
assert aud==12 and ss==[[1,-1,-1],[1,-1,-1],[1,-1,-1],[-1,-1,-1]]
print("All four guarded anchor choices: independent actual projected primitive signs - + + +, absolute gap > 28.")
print("All twelve anchor/receiver combinations: unique original projected D6 and three-tap solve; strict remaining low mark, gap > .0007.")
print("Two separately derived obstructions at this fixed exact scalar/eight fixture. No conclusion for changed geometry.")
