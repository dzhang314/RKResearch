"""Exact forced tails and original eighth/scalar obstructions on both seven-row witnesses."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from runpy import run_path

root=Path(__file__).resolve().parent.parent
with redirect_stdout(StringIO()):
    m=run_path(str(root/"dirk14-degree-seven-moving-head-three-kernel-seventh/replay.py"))
old=m["old"]
Q,O,I,sc,add,mul,ev,dot,hull,prim,pk,card=(m[k]for k in ("Q","O","I","sc","add","mul","ev","dot","hull","prim","pk","card"))
sub=lambda a,b:add(a,sc(b,-1))
quo=old["quo"]

def det(a,b,c):
    return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
def det_input(atoms):
    (p,q,a),(pp,qq,b),(ppp,qqq,c)=atoms
    return add(sc(sub(mul(q,ppp),mul(p,qqq)),b),
               add(sc(sub(mul(qq,ppp),mul(pp,qqq)),-a),sc(sub(mul(q,pp),mul(p,qq)),-c)))

check=[]
for no,case in enumerate(m["fixtures"]):
    eta,X,H,U,A,T,R,mu,atoms=(case[k]for k in ("eta","X","H","U","A","T","R","mu","relations"))
    f=det_input(atoms)
    assert len(f)==10 and 0 not in f[-1]
    g=quo(f,hull(X))
    assert len(g)==3 and 0 not in g[2]
    di=g[1]*g[1]-4*g[0]*g[2]
    assert di>0
    xt=[(-g[1]+i*di.sqrt())/(2*g[2]) for i in (-1,1)]
    assert all(0 in ev(g,z) for z in xt)
    new=[eta*x for x in X+xt]
    allsites=old["sites"]+new
    assert all(abs(u-v)>Q(".008") for i,u in enumerate(allsites) for v in allsites[:i])
    hh=[]
    uu=[]
    L=[[O]*6 for i in range(3)]
    for j in range(3):
        for p,t,h in zip(card(X[:6]),X[:6],H[:6]):
            L[j]=add(L[j],sc(p,h*t**j))
    gap7=[H[6]*X[6]**i-ev(l,X[6]) for i,l in enumerate(L)]
    ds=[]
    for x in xt:
        i,j,z=next((i,j,p) for i,j in ((0,1),(0,2),(1,2))
                   if 0 not in (p:=ev(atoms[i][1],x)*atoms[j][2]-ev(atoms[j][1],x)*atoms[i][2]))
        p,q,a=atoms[i]
        pp,qq,b=atoms[j]
        h=(a*ev(pp,x)-b*ev(p,x))/z
        u=(ev(qq,x)*ev(p,x)-ev(q,x)*ev(pp,x))/z
        assert 0 not in h and 0 not in u
        assert all(0 in (ev(p,x)+h*ev(q,x)+a*u) for p,q,a in atoms)
        hh.append(h)
        uu.append(u)
        Es=[prim(l,x)+h*(pk(l,T,x)-ev(R[i],x))+u*(l[5]-(mu if i==2 else O))
            for i,l in enumerate(L)]
        gap=[h*x**i-ev(l,x) for i,l in enumerate(L)]
        ds.append(det(gap7,gap,Es))
    if no==0:
        assert all(Q(".0003")<t<Q(".001") for t in ds)
    else:
        assert all(t<Q("-400") for t in ds)

    w=[]
    for i,x in enumerate(allsites):
        h=hull(allsites[:i]+allsites[i+1:])
        num=sum((a/(j+1)for j,a in enumerate(h)),O)
        assert 0 not in num
        w.append(num/ev(h,x))
    assert all(0 not in u for u in w)
    assert all(0 in dot(w,[x**j for x in allsites])-I/(j+1) for j in range(14))
    marked=dot(w[5:],[h*ev(old["E"][0],x) for h,x in zip(H+hh,new)])
    assert marked>Q(".001")
    check.append((xt,hh,uu,w,ds,marked))
assert len(check)==2
print("Each of two actual seven-row heads forces exactly two distinct real proper tail labels and fourteen live scalar weights.")
print("Both orientations fail the original eighth three-mark augmented determinant on each head, with strict outward signs.")
print("Independently the actual forced signed scalar pairing H with the first old size-seven residual exceeds .001 in normalized height.")
