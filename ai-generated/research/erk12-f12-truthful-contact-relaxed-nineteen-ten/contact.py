"""Original truthful degree-five F12 contact and relaxed paired raw moments."""
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from importlib.util import spec_from_file_location,module_from_spec
from itertools import combinations
from os import environ
import sympy as S

here=Path(__file__).resolve().parent
repo=Path(environ.get("RK_RESEARCH_DIR","/tmp/rk-moving/ai-generated/research"))
prior=repo/"erk12-f12-six-eval-seventh-release"
m=(prior/"MANIFEST.sha256").read_bytes()
assert sha256(m).hexdigest()==(here/"prior.sha256").read_text().strip()
for row in m.decode().splitlines():
    he,name=row.split()
    assert sha256((prior/name).read_bytes()).hexdigest()==he
sp=spec_from_file_location("old_util",prior/"head.py")
ou=module_from_spec(sp); sp.loader.exec_module(ou)

Z=F(0); O=F(1)
X=S.Symbol("X"); T=O-X
pad,poly,I,ev,ints,add_cov,expand,nodal,dot=(ou.pad,ou.pval,ou.I,ou.e,ou.ints,ou.add_cov,ou.expand,ou.nodal,ou.dot)
def expr(p): return sum(a*X**i for i,a in enumerate(p))
def cv(p):
    s=S.Poly(p,X); return [F(s.nth(i)) for i in range(max(int(s.degree())+1,1))] if not s.is_zero else [Z]
def v(p,c):return F(p.subs(X,c)) if hasattr(p,"subs") else F(p)
def Int(p,c=O):return I(cv(p),c)
def pmom(p,q):return Int(X*T*p*q)
def rk(a):return S.Matrix(a).rank()
def lin(M,B):
    M=S.Matrix(M); B=S.Matrix(B)
    assert M.rows==M.cols==B.rows and B.cols==1
    assert M.det()!=0
    return [F(a) for a in M.inv()*B]
def correction(f, nodes, j):
    return S.prod((X-c)/(nodes[j]-c) for k,c in enumerate(nodes) if j!=k)*f
def card(nodes,j):return correction(1,nodes,j)

def old(emit=False,
        theta=F(5,2),sigma=F(1,2),x=F(4,3),rho=F(2,5),H=F(5,4),tap=Z):
    A,D9,ss=ou.p9.build(theta,sigma)
    assert ss==[Z,O,sigma]
    A4=expr(nodal(ss+[x]))
    den=Int(A4,H); assert den
    y=Int(X*A4,H)/den
    assert len(set(ss+[x,y,H]))==6
    K3=expr(nodal(ss))
    a=(12*theta**2-45*theta+40)/(15*(theta-2)**2)
    b=2/theta
    w=(theta*a)**3*(3*(theta*a)**2-15*theta*a+20)/16
    def Lam(p):return v(p,a)-w*v(p,b)
    vectors=[K3*X**j for j in range(3)]
    g=list(map(Lam,vectors));k=next(i for i,e in enumerate(g) if e)
    U=[vectors[i]-g[i]/g[k]*vectors[k] for i in range(3) if i!=k]
    M=[[v(p,c) for p in U] for c in (x,y)]
    f1,f2=[sum(s*p for s,p in zip(lin(M,r),U)) for r in ([O,Z],[Z,O])]
    assert Lam(f1)==Lam(f2)==0
    qx=[-t for t in ev(D9,x)]+[O,Z];qy=[-t for t in ev(D9,y)]+[Z,O]
    A += [ints(D9,x),[s+tap*t for s,t in zip(ints(D9,y)+[Z],qx[:-1],strict=True)]]
    D11=add_cov(add_cov(expand(D9,11),pad(cv(f1),6),qx),pad(cv(f2),6),qy)
    A=[[rho*t for t in row] for row in A]
    D11=[[t/rho**k for t in row] for k,row in enumerate(D11)]
    old=[rho*c for c in ss+[x,y,H]]
    *_,h=old
    K5=expr(nodal(old[:-1])); K6=(X-h)*K5; R4=S.cancel(K5/X); U5=(X-h)*R4
    assert Int(K5,h)==0 and v(K5,h)
    qh=[-t for t in ev(D11,h)]+[O]
    D=add_cov(expand(D11,12),cv(K5/v(K5,h)),qh)
    A.append(ints(D11,h))
    qx,qy=pad(qx,12),pad(qy,12)
    Q=[qx,qy,qh]
    vals=[[rho*Int(f1,c/rho)-(i==4)*rho*tap,
           rho*Int(f2,c/rho),Int(K5,c)/v(K5,h)] for i,c in enumerate(old[:-1])]+[[Z]*3]
    L=[S.expand(sum(vals[i][j]*card(old,i) for i in range(6))) for j in range(3)]
    assert L[2]==S.expand((expr([Z]+[s/(i+1) for i,s in enumerate(cv(K5))])-K6/6)/v(K5,h))
    ids=[0,7,8,9,10,11]
    for i,c in enumerate(old):
        oldid=ids[i]
        assert sum(A[oldid])==c
        assert ev(D,c)==[int(k==oldid) for k in range(12)]
        assert [u-v0 for u,v0 in zip(ints(D,c),pad(A[oldid],12))]==[
            sum(v0*q[j] for v0,q in zip(vals[i],Q)) for j in range(12)]
    assert ints(D,h)==pad(A[11],12) and all(v(l,h)==0 and v(l,Z)==0 for l in L)
    assert all(ou.det(a[:2],b[:2])!=0 for a,b in combinations(vals[1:5],2))
    assert rk(vals)==3
    if emit:
        print("old degree-five projected decoder rank, three true primitive discrepancies, strict original rows",rk(vals))
        print("literal 12-row truth at h with J_h K_5 exactly zero; old clocks:",*old)
    return dict(A=A,D=D,Q=Q,old=old,h=h,K5=K5,K6=K6,R4=R4,U5=U5,L=L,ids=ids)

def build(emit=False,raw=None,split=None,omega=F(-1,3)):
    S0=old(emit)
    O12,D,Q,oldc,h,K5,K6,R4,U5,L,ids=(S0[k] for k in "A D Q old h K5 K6 R4 U5 L ids".split())
    assert h not in (0,1)
    if raw is None:raw=[F(1,10),F(7,10),h,F(4,5),F(3,5),F(1,4),O]
    assert raw[-1]==1 and len(set(raw))==7 and set(raw)&set(oldc)=={h}
    at=raw.index(h)
    allc=oldc+[c for c in raw if c!=h]
    wb=[Int(card(allc,i)) for i in range(12)]
    assert all(wb)
    if split is None:split=-(abs(wb[5])+1)
    lam=[split if c==h else wb[allc.index(c)] for c in raw]
    b=[Z]*12
    for i,j in enumerate(ids):b[j]=wb[i]-(split if i==5 else 0)
    b+=lam
    assert b[11]>0 and lam[at]<0 and b[11]+lam[at]==wb[5]
    for j in range(12):assert dot(wb,[c**j for c in allc])==O/(j+1)
    eps=dot(wb,[c**12 for c in allc])-O/13
    R6=expr(nodal(raw[:-1]));R7=S.expand((X-1)*R6); R7p=R7.diff(X)
    assert eps==pmom(R4,R6)
    factors=[S.cancel(l/X) for l in L]
    base=[S.cancel((R6-v(R6,omega))/(X-omega)),*[S.cancel((omega**j-X**j)/(X-omega)) for j in range(5)]]
    probes=[[pmom(p,X**j) for j in range(5)] for p in (U5,*factors[:2])]
    Ucoef=lin(probes+[[omega**j for j in range(5)],[pmom(U5,p) for p in base[1:]]],
              [Z]*3+[v(R6,omega),eps-pmom(U5,base[0])])
    U=S.expand(expr(Ucoef));Q5=S.expand(S.cancel((R6-U)/(X-omega)))
    assert S.Poly(U,X).degree()==4 and cv(Q5)[-1]==1 and S.Poly(Q5,X).degree()==5
    assert pmom(U5,Q5)==eps and pmom(U5,U)==0
    u=cv(U)[4]
    T0=[1-c for c in raw];e=[T0[i]*v(Q5,c) for i,c in enumerate(raw)]
    assert e[-1]==0 and all(e[:-1])
    chi=-T0[5]**2/(2*e[5]);e=[chi*v0 for v0 in e]
    eta=[v0*l for v0,l in zip(e,lam)]
    k6=[v(K6,c) for c in raw]
    assert k6[at]==0 and all(k6[i] for i in range(6) if i!=at)
    for j in range(2):assert dot(eta,[c**j*k for c,k in zip(raw,k6)])==0
    cards=[card(raw,j) for j in range(7)]
    l0=[O/v(R7p,c) for c in raw]
    amp=[]
    for j,p in enumerate(L):
        w0=[Int(d*p) for d in cards]
        if j<2:                            # exact moments through five
            a=pmom(Q5,factors[j])
            g=[w+a*l for w,l in zip(w0,l0)]
        else:                              # exact moments through four
            w1=[c*l for c,l in zip(raw,l0)]
            A0=[[dot([x*c**j for x,c in zip(e,raw)],p) for p in (l0,w1)] for j in range(2)]
            rhs=[-dot([x*c**j for x,c in zip(e,raw)],w0) for j in range(2)]
            a,z=lin(A0,rhs)
            assert z==pmom(U,factors[2])/u and z!=0
            g=[w+a*l+z*m for w,l,m in zip(w0,l0,w1)]
        for k in range(6 if j<2 else 5):assert dot(g,[c**k for c in raw])==Int(p*X**k)
        for k in range(2):assert dot(g,[ee*c**k for ee,c in zip(e,raw)])==0
        amp.append([g/l for g,l in zip(g,lam)])
    B=[k6,amp[0],amp[1]]
    assert rk([t[:6] for t in B])==3
    for v0 in B:
        for j in range(2):assert dot(eta,[u0*c**j for u0,c in zip(v0,raw)])==0
    # Original strict weighted reverse half with lambda normalization.
    n=7
    M=[[Z]*n for _ in range(n)]
    a5=(-T0[5]**3/3)/e[5]
    M[5][4]=(T0[4]**2/2+e[4])/T0[5]
    a4=(M[5][4]*T0[5]**2-T0[4]**3/3)/e[4]
    Slope=(a5-a4)/(raw[5]-raw[4])
    def a1(c):return a4+Slope*(c-raw[4])
    for i in range(3,4):
        M[i+1][i],M[i+2][i]=lin([[T0[j]**k for j in range(i+1,i+3)] for k in (1,2)],
                    [T0[i]**2/2+e[i],T0[i]**3/3+e[i]*a1(raw[i])])
    K=[[u0*li for u0,li in zip(t,lam)] for t in B]
    rem=[-sum(q[i]*sum(e[j]*M[j][i] for j in range(i+1,6)) for i in range(3,6)) for q in K]
    en=lin([q[:3] for q in K],rem)
    for i in range(3):
        jjs=list(range(i+1,i+4))
        ys=lin([[T0[j] for j in jjs],[T0[j]**2 for j in jjs],[e[j] for j in jjs]],
                    [T0[i]**2/2+e[i],T0[i]**3/3+e[i]*a1(raw[i]),en[i]])
        for j,v0 in zip(jjs,ys):M[j][i]=v0
    for i in range(6):M[-1][i]=T0[i]-sum(M[j][i] for j in range(i+1,6))
    N=[[M[j][i]*lam[i]/lam[j] for i in range(n)] for j in range(n)]
    ds=[[sum(lam[j]*T0[j]**r*N[j][i] for j in range(n))-lam[i]*T0[i]**(r+1)/(r+1)
         for i in range(n)] for r in range(4)]
    assert ds[0]==[Z]*7 and ds[1]==eta
    assert ds[2]==[e0*a1(c) for e0,c in zip(eta,raw)]
    RN=[sum(eta[j]*N[j][i] for j in range(n)) for i in range(n)]
    assert all(dot(RN,z0)==0 for z0 in B)
    assert at==2 and all(N[at][:at])
    Dcols=list(zip(*D,strict=True)); matrix=O12[:]
    for i,c in enumerate(raw):
        adj=[V[i]-v(p,c) for V,p in zip(amp,L)]
        row=[I(list(p),c)-sum(N[i][j]*poly(p,raw[j]) for j in range(i))+sum(t*q[k] for t,q in zip(adj,Q))
             for k,p in enumerate(Dcols)]
        matrix.append(row+N[i][:i])
        assert sum(matrix[-1])==c
    assert [len(r)for r in matrix]==list(range(19))
    assert len({tuple(pad(row,19)) for row in matrix})==19
    if emit:
        print("literal 19 distinct strict rows; non-folded raw/old faithful h plus separate opposite-sign masses")
        print("contact signed weights and pooled value",b[11],lam[at],wb[5])
        print("raw adjoint degree=6, independent actual lower footprint 3 including bush; all eta entries live off terminal")
        print("physical primitive moments lower through 5 and high through 4; true marked raw rows and D0,D1,D2, eta N tested")
        print("independent nonzero high null-transport coefficient; both earlier raw contact taps nonzero")
        print("true order-11 bush mark eta C^2 K6 nonzero:",dot(eta,[x*x*k for x,k in zip(raw,k6)])>0)
    assert dot(eta,[x*x*k for x,k in zip(raw,k6)])>0
    S0.update(raw=raw,lam=lam,eta=eta,N=N,ds=ds,amp=amp,U=U,Q5=Q5,eps=eps,k6=k6)
    return matrix,b,S0

if __name__=="__main__":build(True)
