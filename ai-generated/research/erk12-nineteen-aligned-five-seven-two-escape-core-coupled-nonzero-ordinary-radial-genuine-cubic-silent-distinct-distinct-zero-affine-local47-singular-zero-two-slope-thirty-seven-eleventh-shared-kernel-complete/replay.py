from pathlib import Path
from hashlib import sha256
from contextlib import redirect_stdout
from io import StringIO
from sympy import Poly,symbols

base=Path(__file__).resolve().parent.parent
pins=[["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-zero-two-slope-thirty-seven-eleventh-shared-old-kernel","8b4277cf48fd97cfe0d413cf9e5667664c992fd9981738e61f744812aa291120"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-zero-two-slope-thirty-seven-eleventh-singular-finite-twelfth-regular-exclusion","a5c46dd761f81f1855209766187c721f391f8c00fecac7a5db8fadc5791b89ad"]]
for n,d in pins:
    assert sha256((base/n/'SHA256SUMS').read_bytes()).hexdigest()==d
f=base/pins[1][0]/'replay.py'
assert sha256(f.read_bytes()).hexdigest()=='133150c20ada6f1ffd55b80947426124e4c70f075b52890111aee6d7ea61411f'
src=f.read_text()
cut="\nM=S['Ext'](Poly.from_dict(C2.monic().to_dict()"
assert src.count(cut)==1
ns={'__file__':str(f)}
out=StringIO()
with redirect_stdout(out):
    exec(compile(src.split(cut,1)[0],str(f),'exec'),ns)
assert out.getvalue().splitlines()==(f.parent/'replay.expected.txt').read_text().splitlines()[:2]
S,K,L,R,X,Y,D,I,H,Mn,zs,C2,p0,cw,e0=(ns[j]for j in
    ('S','K','L','R','X','Y','D','I','H','Mn','zs','C2','p0','cw','e0'))
G,gd,vals,rem0,LLQ,LLT,LLY,LL1=(ns[j]for j in ('G','gd','vals','old_rem','LLQ','LLT','LLY','LL1'))
ar,br,pre0=D['ar'],D['br'],D['fit']
vT,wT,t0,q0,vt,wt=(ns[j]for j in ('vT','wT','t0','q0','YV','YW'))
GG,BB,tap0,tap1=(ns[j]for j in ('GG','BB','old_m0','old_m1'))
dX=X-2
P2,K2=D['P'].a[2],D['G1'].a[2]
hatA,hatB=ar[2].a[0],br[2].a[0]
wrow=sum((a*h for a,h in zip(cw,Mn)),R.zero)
J0=3*(P2*I+K2*H-e0*(hatA*I+hatB*H+wrow)/(L(3)/2))/4
assert J0.degree()<=6
assert rem0(J0-I*LLQ,q0)==R.zero and rem0(J0-I*LLT,t0)==R.zero
assert J0(Y)==I(Y)*LLY and J0(L.one)==I(L.one)*LL1
assert J0(zs)==-e0*wrow(zs)/2
F_A=p0*dX*J0
B=[p0*I,*[H*X**i for i in range(6)],(X-zs)*F_A]
assert all(a.degree()<=8 for a in [*B,F_A])
def oldsolve(rr):
    c=S['solve'](G,rr,L.one)
    if c is None:
        c=[]
        for j in range(8):
            a=[row[:]for row in G]
            for i in range(8):
                a[i][j]=rr[i]
            c.append(S['det'](a,L.one)/gd)
    assert [S['dot'](r,c)for r in G]==rr
    return c
cc=oldsolve(vals(lambda x,v,w,ll:p0*(x-2)*ll))
Kpoly=F_A-S['dot'](cc,B)
assert all(p(zs)==L.zero for p in B) and Kpoly(zs)==F_A(zs)
assert Kpoly(Y)==Kpoly(L.one)==Kpoly(L(2))==L.zero
assert rem0(Kpoly,q0)==rem0(Kpoly,t0)==R.zero
M=S['Ext'](Poly.from_dict(C2.monic().to_dict(),symbols('Z11'),domain=L))
Z=M.generator
norm=lambda u:S['norm_ext'](S['norm_ext'](u))
ev=lambda p,z:sum((M(c)*z**j for (j,),c in p.items()),M.zero)
nk0=S['norm_ext'](Kpoly(zs))
nk=norm(ev(Kpoly,Z))
print('common actual old kernel at donor root and on full regular quadratic, norms',nk0,nk,flush=True)
assert nk0!=K.zero
if nk==K.zero:
    print('unpaid regular kernel factors; full regular kernel remainder',rem0(Kpoly,C2.monic()),flush=True)
    raise SystemExit(0)
Q=C2.monic()
Zp=-M(Q[1,])-Z
assert ev(Q,Zp)==M.zero and norm(Z-Zp)!=K.zero
assert norm(ev(I,Z))!=K.zero and norm(ev(I,Zp))!=K.zero
assert I(zs)==H(zs)==L.zero
print('opposite regular residue distinct (norm) and singular I=H=0, no inverse used there',norm(Z-Zp),flush=True)
tests=[]
for j,Tk in enumerate((lambda x,v,w:x**6,lambda x,v,w:x**3*v,lambda x,v,w:x*w)):
    c=[a.a[0].get((0,),L.zero)for a in pre0(Tk)]
    prim=lambda u,i=j:u**7/7 if i==0 else u*0
    advance=lambda u,v:S['dot'](c,GG(u,v))-prim(u)
    diff=lambda u,v,w:Tk(u,v,w)-S['dot'](c,BB(u,v))
    d=rem0(diff(X,vT,wT),t0)
    ds=[d.get((0,),L.zero),d.get((1,),L.zero),diff(Y,vt,wt)]
    rhs=vals(lambda x,v,w,ll:advance(x,v))
    rhs[-1]+=tap0*ds[0]+tap1*ds[1]
    cf=oldsolve(rhs)
    B_T=I*advance(X,R.zero)+H*(advance(X,R.one)-advance(X,R.zero))+dX*S['dot'](ds,Mn)
    Tfit=S['dot'](cf,B)
    if j==0:
        assert B_T.degree()==9 and B_T[9,]==-I[2,]/7
    assert B_T(Y)==Tfit(Y)
    num=B_T-Tfit
    lam=ev(num,Z)/ev(Kpoly,Z)
    ata=M(num(zs))-lam*M(Kpoly(zs))
    atb=ev(num,Zp)-lam*ev(Kpoly,Zp)
    assert num(zs)==(zs-2)*S['dot'](ds,[a(zs)for a in Mn])
    n0,n1=norm(ata),norm(atb)
    tests.append((n0,n1))
    print('whole-cubic×C2 actual cleared upper residual norms at singular and other regular roots',j,n0,n1,flush=True)
if not all(any(r[k]!=K.zero for r in tests)for k in (0,1)):
    print('retain every zero-norm residual component not excluded by a unit test',flush=True)
