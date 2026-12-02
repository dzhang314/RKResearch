#!/usr/bin/env python3
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from pathlib import Path
import runpy
from flint import arb, arb_mat, arb_poly

R=Path(__file__).resolve().parents[1]
D0=R/"dirk14-diffuse-d2-direct-signed-degree-five-exterior-eight"
M0=D0/"SHA256SUMS"
assert sha256(M0.read_bytes()).hexdigest()=="67dd2a68090dc0b88706914d7ab1095bb98fbbf9b5a7a889295d8cfba9b9c0e2"
for line in M0.read_text().splitlines():
    h0,f0=line.split(maxsplit=1)
    assert sha256((D0/f0).read_bytes()).hexdigest()==h0
with redirect_stdout(StringIO()) as cap:
    P=runpy.run_path(str(D0/"replay.py"))
assert cap.getvalue()==(D0/"expected.txt").read_text()
for n0 in ("Q","I","Z","B","D","a","b","AB","fn","jacs","norms","nz","eq","root","pp","pe","psub","monic_div",
           "hull","dot","int0","old"):
    globals()[n0]=P[n0]

cases=[
    (("1.189766697902972446208684252151219639543085",
      "-2.877943441149905944326768773780615920908516",
      "-.3211613954399801752936308609378836152016255"),
     ((".1098",".1102"),(".3062",".3068"),(".5394",".5399")),
     (".09248",".09250"),(".07200",".07202"),("-.74318","-.74315"),
     ".0267","5.6e-16"),
    (("1.305291880007575894631527572849171819361193",
      "-1.877227289843971164691674378873558071346481",
      "-.2874176767194770355051142992350512583448543"),
     ((".1092",".1096"),(".3059",".3064"),(".9240",".9246")),
     (".11560",".11563"),(".01333",".01335"),("-.53136","-.53133"),
     ".0239","3.2e-15"),
]
def certify(case):
    seeds,intervals,qbox,pbox,dbox,gap,wmin=case
    def jac(z):
        ds=[D(x,[I if j==k else Z for j in range(6)])for k,x in enumerate(z)]
        return arb_mat([p.d[:3]for p in fn(*ds)])
    mid=[B(s).mid()for s in seeds]
    for j in range(6):
        r=jac(mid).inv()*arb_mat([[p]for p in fn(*mid)])
        assert all(abs(v)<B("1e-6")for v in r)
        mid=[(a-b).mid()for a,b in zip(mid,r)]
    rad=B("1e-43")
    box=[t+arb(0,rad.upper())for t in mid]
    J=jac(mid).inv()
    C=arb_mat([[J[i,j].mid()for j in range(3)]for i in range(3)])
    assert all(C[i,j].is_exact()for i in range(3)for j in range(3))
    nz(C.det())
    EE=arb_mat([[I if i==j else Z for j in range(3)]for i in range(3)])-C*jac(box)
    k=B("1e-6")
    assert all(sum(abs(EE[i,j])for j in range(3))<k for i in range(3))
    dd=C*arb_mat([[x]for x in fn(*mid)])
    assert all(abs(t)+k*rad<rad for t in dd)
    d,y8,e=box
    assert B("1.18")<d<B("1.31") and B("-.322")<e<B("-.287")
    rs,v=fn(*box,full=True)
    for q in (*rs,*v["rem"],v["first"],v["sur"]):eq(q)
    for lohi,x in ((qbox,v["q"]),(pbox,v["p8"]),(dbox,v["d8"])):
        lo,hi=lohi;assert B(lo)<x<B(hi)
    nz(v["piv"])
    for z,t,p in zip(v["d0"],v["d1"],v["rhs"]):eq(v["p8"]*z+v["d8"]*t-p)
    eq(sum(c/g for c,g in zip(v["cv"],v["gall"][1:])))
    T=arb_poly(v["T"]);K=v["K"];la=v["lam"]
    xE=[root(T,l,r,Q("1e-28"))for l,r in intervals]
    xa=[*v["pph"],I,b,a,*xE]
    assert len(xa)==14
    for i,x in enumerate(xa):
        nz(la(x/e))
        for x0 in xa[:i]:assert abs(x-x0)>B(gap)
    for x in (a,b,*xE):
        eq(T(x));nz(T.derivative()(x))
    Om=arb_poly(hull(xa))
    for q in (Om-arb_poly(pp([Z,-K,K],pp(v["H7"],v["T"])))).coeffs():eq(q)
    Iv=[nz(pe(int0(hull(xa[:j]+xa[j+1:])),I))for j in range(14)]
    w=[q/nz(Om.derivative()(x))for x,q in zip(xa,Iv)]
    assert all(abs(u)>B(wmin)for u in w)
    gl=[Z if j in (0,8,9)else nz(K*x*la(x/e)/u)for j,(x,u) in enumerate(zip(xa,Iv))]
    for g1,g2 in zip(gl,v["gall"]):eq(g1-g2)
    for j in (*range(1,8),*range(10,14)):eq(Iv[j]*gl[j]-K*xa[j]*la(xa[j]/e))
    for j in range(14):eq(dot(w,[x**j for x in xa])-I/(j+1))
    err=nz(dot(w,[x**14 for x in xa])-I/15)
    F6=v["F6"];r6=psub([0,0,0,0,0,0,1],F6)[:6]
    for i,(rk,t,g0) in enumerate(zip(v["rows"],v["ys"],gl)):
        assert len(rk)==i+1
        rw=[e*w[i]*x/nz(w[j])for j,x in enumerate(rk)]+[Z]*(7-i)
        assert len(rw)==8 and all(z==0 for z in rw[i+1:])
        action=lambda f:dot(rw,[w[j]*f(y,gl[j])for j,y in enumerate(v["ys"])])/(e*w[i])
        for m,z in enumerate(v["sva"](t,g0)):eq(action(lambda t,g:t**m)-z)
        zz=pe(int0(r6),t)+g0*dot(r6,v["rat"](t))+sum(rk[j]*pe(F6,v["ys"][j])for j in range(6,len(rk)))
        eq(action(lambda t,g:t**6)-zz)
        for m,z in enumerate(v["mar"](t)):eq(action(lambda t,g:g*t**m)-g0*z)
    assert B("2.3668")<old((I-a)/(I-b),I-b,[*xa[1:8],*xE])<B("2.3670")
    cc5=-nz(arb_poly(jacs[6])(b))/nz(arb_poly(jacs[5])(b))
    P0,r0=monic_div(arb_poly(jacs[6])+cc5*arb_poly(jacs[5]),AB)
    for z in r0:eq(z)
    R3,r0=monic_div(K*T,AB)
    for z in r0:eq(z)
    PH=arb_poly(v["H7"])*R3
    IC=arb_poly([sum(Om[m]/(m-j)for m in range(j+1,15))for j in range(14)])
    _,re=monic_div(P0*IC*(1/K),PH)
    for z in re[5:]:eq(z)
    nG=arb_poly(re[:5]);eq(nG[4]+cc5*norms[5]/K);nz(nG[4])
    for j in (*range(1,8),11,12,13):eq(nG(xa[j])*gl[j]/la(xa[j]/e)-xa[j]*P0(xa[j]))
    q,s=v["q"],v["s"]
    _,lr=monic_div(nG,arb_poly([e*e/q,s*e/q,1]))
    nz(lr[1])
    return dict(box=box,o=v,xa=xa,w=w,g=gl,err=err,lin=lr[1],T=T,Omega=Om)

leaves=[certify(u)for u in cases]

for i,v in enumerate(leaves):
    el,eh=(("1.569e-7","1.570e-7"),("1.549e-7","1.550e-7"))[i]
    gl,gh=(("-75.52","-75.51"),("-87.15","-87.14"))[i]
    xl,xh=((".92428",".92429"),(".53954",".53956"))[i]
    assert B(el)<v["err"]<B(eh) and B(gl)<v["lin"]<B(gh)
    assert B(xl)<v["xa"][7]<B(xh)
print("Two disjoint negative-scale outward contractions with live actual seventh/eighth taps and paired-rank remainders.")
print("Each pays fourteen signed scalar moments, eleven cofactor heights, all eighty literal chronological comparisons, and old restore denominator checks.")
print("Both have strict scalar size-fifteen defects. Neither is a ninth or an ordinary DIRK14 tableau.")
