from hashlib import sha256
from math import prod
from pathlib import Path
p=Path(__file__).resolve().parents[1]/"dirk14-degree-seven-cauchy-three-shared-live-triple-prefix"/"replay.py"
assert sha256(p.read_bytes()).hexdigest()=="aa597066ce3e113f437c072b8fd0885925b8ccdc188b7ca3f635f270e80af082"
original=p.read_text()
head,part=original.split("def build(zseed,case):\n",1)
def one(src,old,new):
    assert src.count(old)==1,old
    return src.replace(old,new,1)
part="def build(zseed,case):\n"+part.split("    W=masses(X8)",1)[0]
part=one(part,'    assert abs(det(M2)).lower()>bb("1e-6")','    assert nz(det(M2))')
part=one(part,'    assert bb(".0277")<kz<bb(".0279")','    assert bb("1.22795")<kz<bb("1.22797")')
part=one(part,'    kq=O/2','    kq=Z')
part=one(part,'        assert all(0 not in vp0[i]for i in (9,10,11))','        assert all(0 not in vp0[i]for i in (9,10))')
left=part.index("    off=(Z,p0,r0)")
right=part.index("    D3p=",left)
part=part[:left]+"""    for P in dec_d:
        for i in oldmask:check(ev(P,O-Cphys[i]))
    for d in dvec[:2]:check(dot(nu,d))
    assert form([P[5:]for P in dec_d])[0]==3
"""+part[right:]
part+='    return dict(locals())\n'
d={"__file__":str(p)}
exec(compile(head+part,str(p),"exec"),d)
globals().update({k:d[k]for k in ('bb','Z','O','E','J','RR','u','FF','U','box','det','tr','ev','jac6','Q','nz','check','roots')})
S8=lambda t:t*(t-O)*ev(jac6,t)
a=RR[3]
lam=O-a
s=O-lam*u
S0=nz(S8(s))
def ch(v):
    D0=det(tr([FF,U,E(v),J(u)]))
    D1=det(tr([FF,U,E(v),J(v)]))
    return S0*D1-S8(O-lam*v)*D0,D0,D1
lo,hi=Q(".80294584424"),Q(".80294584427")
bbx=box(lo,hi)
assert abs(ch(bbx)[1]).lower()>bb("1e-7")
assert abs(det(tr([FF,U,E(bbx),E(O/lam)]))).lower()>bb(".6")
assert abs(S8(O-lam*bbx)).lower()>bb("1e-5")
sg=O if nz(ch(bb(lo))[0])>0 else -O
assert sg*nz(ch(bb(hi))[0])<0
while hi-lo>Q(1,10**112):
    m=(lo+hi)/2
    ym=nz(ch(bb(m))[0])
    if sg*ym>0:lo=m
    else:hi=m
v=box(lo,hi)
z=O-lam*v
q=O/lam
check(ch(v)[0])
N=ch(v)
K=nz(N[2]/nz(N[1]))
check(K*S0-S8(z))
assert all(abs(X-Y).lower()>bb(".06")for i,X in enumerate([Z,a,z,s,O])for Y in [Z,a,z,s,O][i+1:])
d.update(lam=lam,v=v,q=q,V=E(v),Jv=J(v))
BBS=[d["build"](x,i)for i,x in enumerate(roots,1)]
for BB in BBS:
    T=BB["offpol"](BB["rh0"])
    Cphys=BB["Cphys"]
    for i,t in zip((0,7,9,10,11),(O,a,s,z,Z),strict=True):check(O-Cphys[i]-t)
    chi=nz(BB["rh0"][9])/S0
    def polprod(A,B):
        return [sum((a*b for j,a in enumerate(A)
                     for i,b in enumerate(B)if i+j==k),start=Z)
                for k in range(len(A)+len(B)-1)]
    Svec=polprod([Z,-O,O],jac6)
    Bpoly=polprod(polprod([Z,-O,O],[-s,O]),polprod([-z,O],[-a,O]))
    ratio=[chi*c-b for c,b in zip(Svec,T+[Z],strict=True)]
    P3=d["solve"]([[bb(j)**l*ev(Bpoly,bb(j))for l in range(4)]for j in (2,3,4,5)],
                  [ev(ratio,bb(j))for j in (2,3,4,5)])
    correct=polprod(Bpoly,P3)
    for xx,yy in zip(ratio,correct,strict=True):check(xx-yy)
    print(f"Seed {BB['case']}: five distinct actual old copies; both literal sixth marks are zero at 0, 1 and a, live at s and z, and match the Jacobi ratio.")


# Unconditional polynomial part of the seventh-print gate.
S=d["S"]; X=d["x"]
j6=S.Poly(S.jacobi(6,1,1,2*X-1),X).monic().as_expr()
j6a=S.Poly(S.jacobi(6,1,0,2*X-1),X).monic().as_expr()
R1=X*j6
R2=j6a
assert S.degree(R1,X)==7 and S.degree(R2,X)==6
for H in (R1,R2):
    for k in range(6):
        assert S.integrate((1-X)*H*X**k,(X,0,1))==0
assert R1.subs(X,0)==0 and R2.subs(X,0)!=0
check(ev(d["coef"](j6),a))
C=d["coef"](j6a)
ratio=(O-a)*ev(C,a)/nz(ev(C,Z))
assert bb(".11633")<ratio<bb(".11634")

# Re-read the actual primitive at the original coordinates, not the degree-seven decoder.
for V0 in BBS:
    C0=V0["Cphys"]; A0=V0["Ac"]
    P=[d["dot"](L,[c**7 for c in C0])-C0[i]**8/8 for i,L in enumerate(A0)]
    check(P[0])
    assert bb(".00260")<P[11]<bb(".00262")
    assert bb("-6.26e-8")<P[7]<bb("-6.20e-8")
    assert bb(".0003037")<ratio*P[11]<bb(".0003039")
    print(f"Seed {V0['case']}: original seventh print at a is strictly negative, forced orthogonal value strictly positive.")
