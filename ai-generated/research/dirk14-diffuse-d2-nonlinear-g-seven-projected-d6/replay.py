#!/usr/bin/env python3
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from pathlib import Path
import runpy,sys
R=Path(__file__).resolve().parents[1]
pins={
    "dirk14-diffuse-d2-nonlinear-g-seven-zero-self-seven":"19abb123d6b18604e9751c0fbd799cc0b44f12c50df001347f70929d3b4c08ba",
    "dirk14-diffuse-d2-nonlinear-g-seven-affine-cofactor":"4b92f0ce814d9946ce43b09ff2d62c41e1b9b0540009a131dcae0f9917819c8b",
}
for leaf,h in list(pins.items())[:2]:
    P=R/leaf;m=P/"SHA256SUMS"
    assert sha256(m.read_bytes()).hexdigest()==h
    for l in m.read_text().splitlines():
        a,f=l.split(maxsplit=1);assert sha256((P/f).read_bytes()).hexdigest()==a
def replay(leaf):
    p=R/leaf
    sys.path.insert(0,str(p))
    with redirect_stdout(StringIO()) as f:U=runpy.run_path(str(p/"replay.py"))
    assert f.getvalue()==(p/"expected.txt").read_text()
    return U
for j,leaf in enumerate(list(pins)[:2]):
    U=replay(leaf)
    B,I,Z,Y,nz,pe,dot,F6,qr,rho,ff,h,b,close=tuple(U[x]for x in
      ("B","I","Z","Y","nz","pe","dot","F6","qr","rho","ff","h","b","close"))
    from circuit import hull,pd,psub,pm
    ap=U["ap"]if j else U["arb_poly"];am=U["am"]if j else U["arb_mat"]
    ys,t,ea,ell,V0=(U["zt"],U["t"],U["AB"],U["ell"],U["s"])if j else (
        U["ys"],U["t7"],U["es"],U["ell"],Z)
    F7=hull(ys);f6=ap(F6)
    a0,rem=pd(ea[0],F7)
    for x in rem:close(x)
    ae,rem=pd(psub(ea[1],pm(ea[0],rho)),F7)
    for x in rem:close(x)
    a0,ae=ap(a0),ap(ae)
    q0,q1,q2=[ap(q)for q,r in qr]
    e=q1-rho*q0;et=nz(e(t));qt=nz(q0(t));g=nz(q0[1])
    st=[]
    for x in ff:
        y=x/h;dy=nz(y-t);la=nz(1+V0*y)
        fy=nz(f6(y))
        w=e[1]+e[2]*(y+t)
        close(e(y)-et-dy*w)
        p=nz(g*et-qt*w)
        D=(et*a0(y)-qt*ae(y))/p
        l=(ae(y)-D*w)/et
        fin=(ae(y)+la*e(y))*D-la*dy*ae(y)
        d=D/la
        k=fy*(dy*l-D)/nz(la*f6(t))
        close(k*f6(t)*q0(t)+d*fy*q0(y)-pe(ea[0],y)/la)
        close(k*f6(t)*q1(t)+d*fy*q1(y)-pe(ea[1],y)/la)
        r2=k*f6(t)*q2(t)+d*fy*q2(y)-pe(ea[2],y)/la
        close(fin*fy*dy/la**2-(1+ell[1])*r2)
        assert abs(fin)>B(".008")
        nz(r2);st.append(1 if fin>0 else -1)
    assert st==[1,-1,-1,-1,-1]
    for a in ff:
        B3=(Y-I)*(Y-b)*(Y-a);J=B3.derivative()
        for y in ff:
            if y is a:continue
            rest=[x for x in ff if x is not a and x is not y]
            M=am([[Q(x)for x in rest]for Q in (J,Y*J,B3)])
            assert abs(M.det())>B(".000006")
            c=M.inv()*am([[-J(y)],[-y*J(y)],[-B3(y)]])
            assert all(0 in v for v in [t[0]+Q(y)for t,Q in zip(
              (M*c).tolist(),(J,Y*J,B3))])
    print(("Affine" if j else "Constant")+" cofactor: all 20 actual three-site projected D6 minors live; an arbitrary proposed eighth D6 value can be paid.")
    print(("Affine" if j else "Constant")+" cofactor: normalized remaining mark signs + - - - -, gap > .008; both earlier original marks audited at the unique tap solution.")
