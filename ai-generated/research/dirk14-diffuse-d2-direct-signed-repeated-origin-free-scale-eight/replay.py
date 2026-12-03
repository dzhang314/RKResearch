#!/usr/bin/env python3
from hashlib import sha256
from pathlib import Path
from types import FunctionType
import runpy

D0=Path(__file__).resolve().parents[1]/"dirk14-diffuse-d2-direct-signed-repeated-origin-oriented-eight"
M0=D0/"SHA256SUMS"
assert sha256(M0.read_bytes()).hexdigest()=="fdf4a600ca67fae32a937270f4945ac6ba60dd122b806565ffa146d921cd711e"
for line in M0.read_text().splitlines():
    hh,nm=line.split(maxsplit=1)
    assert sha256((D0/nm).read_bytes()).hexdigest()==hh
P0=runpy.run_path(str(D0/"replay.py"))
for k in ("Q","B","Ib","Zb","arb","arb_mat","arb_poly","Jet","Pdot","Pvalue","Pscale","Ptimes",
          "Sprod","dot","RAW","frame","nz","eqz","contraction","OLD"):
    globals()[k]=P0[k]

def free(C,v,y,eta,rest,full=False):
    old,out=frame(C,v,y,eta,rest,True)
    zero,one=C(Q(0)),C(Q(1))
    ys=[out["zz"][i]for i in (1,2,3,4,6,7)]
    gs=[out["g"][i]for i in (1,2,3,4,6,7)]
    l=[Pvalue(out["lax"],t)/(g*Sprod(t-x for j,x in enumerate(ys)if j!=i))
       for i,(t,g) in enumerate(zip(ys,gs))]
    jj=out["J"]
    ev=[[Pvalue(p,eta*t)for t in ys]for p in jj[:7]]
    a=[dot(w,l)for w in ev]
    b=[dot(w,[p*t for p,t in zip(l,ys)])for w in ev]
    nu=-a[6]/b[6]
    dc=Pdot(jj[:6],[(x+nu*y)/C(n)for x,y,n in zip(a,b,RAW[-2])])
    lc=dc[5]
    V=Pscale(dc,one/lc)
    K=-eta**5/lc
    eq=[old[0],*[Pvalue(V,t)for t in rest],old[-1]]
    if not full:return eq
    mult=[one,nu]
    out.update(nu=nu,psi1=b[6],exact_scale=a[6]+nu*b[6],V=V,K=K,
        lax=Ptimes(out["lax"],mult),Pn=[Ptimes(p,mult)for p in out["Pn"]],
        marks=[Ptimes(p,mult)for p in out["marks"]])
    return eq,out

ET=B(Q(11,20))
CT=(
    ".16127394352445005649915886234036684396619777321093386085948651107945080830493468680044957727847950896190433695640065",
    ".12278871924225682045086600352365789017879237497469133600018225281256857816989895037140896342330363686971243739813418",
    ".20505063154559991058448258723295756156861970025629690882788492120566607570299633668370367259069979388031842909038265",
    ".3934602821939291210183064321017748734942632182067390504150274323168738436765961254526035383168035976492262311995137",
    ".60197925294818236164071876128610080246568565498745086853316887872387443970210345582572059047328339466067934717005963",
    ".79393147612788665567812879962647690990299098521225665098393893782850437689517190589470350236664954189650717901740049",
    ".93516663006031189360069746535960226494055919758807686735896889204604473163176105730502396567658376763562909911898638",
)
def wd(x,i):
    return Jet(x,[Ib if j==i else Zb for j in range(8)])
def deriv(x):
    v,y,*ls=[wd(a,i)for i,a in enumerate(x)]
    return arb_mat([p.d[:7]for p in free(B,v,y,ET,ls)])
def movepoint():
    co=[arb(t).mid()for t in CT]
    R=arb("1e-60").upper()
    bb=[c+arb(0,R)for c in co]
    dc=deriv(co).inv()
    H=arb_mat([[dc[i,j].mid()for j in range(7)]for i in range(7)])
    assert all(H[i,j].is_exact()for i in range(7)for j in range(7))
    nz(H.det())
    D=arb_mat([[Ib if i==j else Zb for j in range(7)]for i in range(7)])-H*deriv(bb)
    q=arb("1e-10")
    assert all(sum(abs(D[i,j])for j in range(7))<q for i in range(7))
    f0=H*arb_mat([[r]for r in free(B,*co[:2],ET,co[2:])])
    assert all(abs(p)+q*R<R for p in f0)
    return [*bb[:2],ET,*bb[2:]]
def linear_control():
    v,y,eta,*t=[wd(x,i)for i,x in enumerate(contraction())]
    eq,o=free(B,v,y,eta,t,True)
    mask=[0,1,3,4,5,6,7]
    D=arb_mat([[p.d[j]for j in mask]for p in eq])
    nz(D.det());nz(o["psi1"].x)
    der=D.inv()*arb_mat([[-p.d[2]]for p in eq])
    dd=o["nu"].d[2]+dot(der,[o["nu"].d[j]for j in mask])
    assert arb("8.7")<dd<arb("9.5")
    assert abs(der[2,0])>arb(".01") and abs(der[3,0])>arb(".01")
    print("Strict implicit scale direction: d nu/d eta in (8.7,9.5); both actual old anchors move.")
def posfixed():
    z=movepoint()
    v,y,eta,a,b,c,d,f=z
    rs,o=free(B,v,y,eta,[a,b,c,d,f],True)
    for q in rs:eqz(q)
    eqz(o["exact_scale"]);nz(o["psi1"])
    assert arb("-.207")<o["nu"]<arb("-.206")
    sa,sb=o["lax"][1:3]
    assert abs(sa*(sa*sa-2*sb))>arb("1")
    print("Genuinely quadratic cofactor: fixed physical scale 11/20, extra coefficient in (-.207,-.206); high complement live.")
    return z,o

def physical(z,o):
    v,y,eta,a,b,c,d,f=z
    A,gs,ys,P,marks,lam,J=(o[k]for k in ("A","g","zz","Pn","marks","lax","J"))
    assert o["Dt"]>arb(".0003") and o["Dy"]>arb(".0008")
    assert all(abs(o[j])>arb(".0002")for j in ("y7","y6","d8"))
    proper=[eta*ys[i]for i in (1,2,3,4,6,7)]
    xx=[Zb,Ib,*proper,a,b,c,d,f]
    assert len(xx)==13 and all(Zb<x<Ib for x in xx[2:])
    for i,x in enumerate(xx):
        assert abs(Pvalue(lam,x/eta))>arb(".22")
        for zz in xx[:i]:assert abs(x-zz)>arb(".018")
    HH=lambda xs:Sprod(arb_poly([-p,Ib])for p in xs)
    Om=HH(xx)
    CC=arb_poly([Zb,-Ib,Ib])*HH(proper)*arb_poly(o["V"])
    for j in range(14):eqz(Om[j]-CC[j])
    def J0(p,k=0):
        return sum((p[j]/(j+1+k)for j in range(len(p))),Zb)
    eqz(J0(Om))
    I=arb_poly([sum((Om[m]/(m-j)for m in range(j+1,14)),Zb)for j in range(13)])
    D=Om.derivative()
    ww=[nz(I(x))/nz(D(x))for x in xx]
    MM=[o["K"]/D(x)if i not in (1,9)else Zb for i,x in enumerate(xx)]
    for i,j in zip(range(2,8),(1,2,3,4,6,7)):
        eqz(I(xx[i])*gs[j]-o["K"]*Pvalue(lam,ys[j]))
    w6=MM[0]/gs[5]
    w=[ww[0]-w6,*ww[2:6],w6,*ww[6:8],*ww[10:],ww[8]]
    H=[Zb,*MM[2:6],MM[0],*MM[6:8],*MM[10:],MM[8]]
    coords=[*[eta*t for t in ys],c,d,f,a]
    assert all(abs(t)>arb(".000035")for t in [*w,ww[1],ww[9]])
    assert all(abs(h)>arb("1e-10")for h in H[1:])
    for j in range(14):
        eqz(dot(ww,[x**j for x in xx])-Ib/(j+1))
    for j in range(10):
        eqz(dot(MM,[(x-Ib)*(x-b)*x**j for x in xx]))
    dd=-J0(Om,1)
    nz(dd)
    eqz(dot(ww,[x**14 for x in xx])-Ib/15-dd)
    print("Original degree-13 signed scalar exactness and ten cardinal marked moments; 13 sites in [0,1], gaps > .018.")
    print("All 14 assigned physical weights have magnitude > .000035; scalar order-15 defect sign:",1 if dd>0 else -1)
    count=0
    for i,ti in enumerate(ys):
        m=[eta*w[i]*p/nz(w[j])for j,p in enumerate(A[i])]
        for j,p in enumerate(P):
            eqz(dot(m,[s*t**j for s,t in zip(w,ys)])-eta*(w[i]*ti**(j+1)/(j+1)+H[i]*Pvalue(p,ti)))
            count+=1
        for j,p in enumerate(marks):
            eqz(dot(m,[s*r*t**j for s,t,r in zip(w,ys,gs)])-eta*H[i]*Pvalue(p,ti))
            count+=1
    assert count==80
    print("All 80 original raw comparisons pass, with distinct live origin shares and genuine repeated-origin donor taps.")
    F=HH([Ib,a,b])**2
    U=[F.derivative(),arb_poly([Zb,Ib])*F.derivative(),F]
    nz(arb_mat([[p(x)for x in (c,d,f)]for p in U]).det())
    for i,n in [(11,5),(12,6)]:
        nz(arb_mat([[*[q*x**j for j in range(n+1)],*[h*x**j for j in range(5)]]
                for x,q,h in zip(coords[:i],w[:i],H[:i])]).det())
    for p in [*P[:6],*marks]:
        for u in U:eqz(dot(H,[Pvalue(p,x/eta)*u(x)for x in coords]))
    lc=nz(P[6][6])
    raw=dot(H,[Pvalue(P[6],x/eta)*F(x)for x in coords])
    nz(raw);eqz(raw-o["K"]*lc/eta**6)
    print("Lower projected targets kill U'; the uncorrected degree-six numerator has strictly nonzero F pairing.")
    return a,b,coords
def old_moved(a,b,nodes):
    def odd(f,lo,hi,n):
        assert (lo,hi)==("1.54","1.555") and f.degree()==2
        r=f[1]**2-4*f[2]*f[0];assert r>0
        x=(-f[1]-r.sqrt())/(2*nz(f[2]))
        nz(f.derivative()(x));eqz(f(x))
        assert arb("1.15")<x<arb("1.17")
        return x
    d=OLD["old_guard"]
    g=FunctionType(d.__code__,{**d.__globals__,"root":odd})
    nz(g((Ib-a)/(Ib-b),Ib-b,nodes[:-1]))
    print("The moved old eight and its non-anchor restoration divisors replay; no later row or ordinary-order claim.")

if __name__=="__main__":
    linear_control()
    z,o=posfixed()
    old_moved(*physical(z,o))
