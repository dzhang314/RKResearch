#!/usr/bin/env python3
from contextlib import redirect_stdout
from io import StringIO
from hashlib import sha256
from pathlib import Path
import runpy
from flint import arb,arb_mat,ctx
R=Path(__file__).resolve().parents[1]
P0=R/"dirk14-diffuse-d2-quintic-nonzero-shift-scalar"
man=P0/"SHA256SUMS"
assert sha256(man.read_bytes()).hexdigest()=="bdd28e8deb1fe718493c5ccf6155385f519a8ba8676f39cf3ad67a0ce7a1b18d"
for l in man.read_text().splitlines():
    h,n=l.split(maxsplit=1); assert sha256((P0/n).read_bytes()).hexdigest()==h
with redirect_stdout(StringIO()) as old:
    U=runpy.run_path(str(P0/"replay.py"))
assert old.getvalue()==(P0/"expected.txt").read_text()
ctx.dps=210
b,z=U["b"],U["z"]
I,Z=b(1),b(0)
eta,ff=U["eta"],U["ff"]
def ev(p,x):
    v=Z
    for a in p[::-1]:v=v*x+a
    return v
L=[z,-z*(4*z-1)/(z+2),z*(4*z-1)*(z*z+11*z-3)/((z+2)*(4*z+5)),
    -z*(4*z-1)*(7*z**3+23*z*z-14*z+2)/((z+1)*(z+2)*(4*z+5))]
R=[I,-I,*L];inv=[I]
for k in range(1,6):inv.append(-sum((R[j]*inv[k-j]for j in range(1,k+1)),Z))
t=(1-z)/(2*z+1)
la=-(2*z+1)*(4*z-1)/((z-1)*(8*z+1))
def full(y,ell):
    A=[];B=[]
    for k in range(5):
        m=[-L[k-1-j]for j in range(k)]+[I,-I]
        jj=[Z,*[a/(j+2)for j,a in enumerate(m)]]
        C=sum((a*inv[i]*y**(j-i-1)for j,a in enumerate(jj)for i in range(j)),Z)
        K=t**k+la*ev(m,t)
        A.append([ev(m,y),-ev(jj,y),y**k,K,-(L[k]if k<4 else ell)])
        B.append(-C)
    F=[arb_mat(A).det()]
    for j in range(5):
        C=[row[:]for row in A]
        for k in range(5):C[k][j]=B[k]
        F.append(arb_mat(C).det())
    return F

def mul(p,q):
    r=[Z]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q):r[i+j]+=a*b
    return r
def calc(y):
    k=full(y,Z);v=[x-h for x,h in zip(full(y,I),k)]
    Ls=[[a,d]for a,d in zip(k,v)]
    P=[a-b for a,b in zip(mul(Ls[1],Ls[0]),mul(Ls[2],Ls[3]))]
    d=P[1]**2-4*P[0]*P[2]
    assert 0 not in v[0] and 0 not in P[2] and d>0
    vs=-k[0]/v[0]
    assert 0 not in (k[1]+v[1]*vs)
    ws=sorted([(-P[1]-d.sqrt())/(2*P[2]),(-P[1]+d.sqrt())/(2*P[2])],key=lambda r:r.mid())
    assert ws[0]<ws[1]
    out=[]
    for W in ws:
        cc=[a+s*W for a,s in zip(k,v)]
        for j in (0,2,3,4):assert 0 not in cc[j]
        Q=ev(P,W)
        assert 0 in Q and abs(Q)<b("1e-55")
        out.append([W,*[q/cc[0]for q in cc[1:]]])
    return out
boxes=[((".00694570",".00694571"),(".00707162",".00707164")),
       ((".00695145",".00695147"),(".00738939",".00738941")),
       ((".00695184",".00695186"),(".00748594",".00748596"))]
CASES=[]
for i,(Y,bs) in enumerate(zip(ff,boxes),1):
    r=calc(Y/eta)
    for (w,*_), (l,h) in zip(r,bs):assert b(l)<w<b(h)
    CASES.append(r)
    print(f"Receiver {i}: two live simple real quadratic roots, all true coefficient pivots, and strict inconsistency at the only singular determinant.")
print("Six exact gate candidates only; the actual cardinal affine hull and both literal low conditions remain to be paid.")
