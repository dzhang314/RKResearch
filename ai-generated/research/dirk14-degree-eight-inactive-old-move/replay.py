from contextlib import redirect_stdout
from functools import lru_cache
from hashlib import sha256
from io import StringIO
from math import prod
from pathlib import Path
from runpy import run_path

p=Path(__file__).resolve().parents[1]/"dirk14-degree-seven-cauchy-zero-whole-pool-radical-five"/"replay.py"
assert sha256(p.read_bytes()).hexdigest()=="e601b0e6ee790f00e208f1d02ecc12cf0b8420cba357a1ee59698082fcffec14"
out=StringIO()
with redirect_stdout(out):prior=run_path(str(p))
assert out.getvalue()==p.with_name("expected.txt").read_text()
d=prior["d"]
bb,Z,O,a,s,u,lam,RR,FF,U,det,tr,ev,box,J,E,jac6,BBS,Q,nz,check=[prior[k]for k in
    ("bb","Z","O","a","s","u","lam","RR","FF","U","det","tr","ev","box","J","E","jac6","BBS","Q","nz","check")]
dot,solve,form,integ,tree=[d[k]for k in ("dot","solve","form","integ","tree")]
S,X=d["S"],d["x"]
J5=d["coef"](S.Poly(S.jacobi(5,1,1,2*X-1),X).monic().as_expr())
P6=lambda x:(x-O)*ev(jac6,x)
S0=nz(P6(s))
e=RR[0]
check(ev(jac6,a));check(ev(jac6,e))

def isolate(f,lo,hi,digits):
    L,H=map(Q,(lo,hi))
    q0=nz(f(bb(L)))
    sg=O if q0>0 else -O
    assert sg*nz(f(bb(H)))<0
    while H-L>Q(1,10**digits):
        M=(L+H)/2
        if sg*nz(f(bb(M)))>0:L=M
        else:H=M
    iv=box(L,H)
    check(f(iv))
    return iv

def gate(t):
    A=det(tr([FF,U,E(t),J(u)]))
    B=det(tr([FF,U,E(t),J(t)]))
    return S0*B-P6(O-lam*t)*A,A,B

VL,VH="1.29402090160","1.29402090166"
VD=box(Q(VL),Q(VH))
assert bb(".0123")<gate(VD)[1]<bb(".0124")
assert abs(P6(O-lam*VD)).lower()>bb(".00004")
v=isolate(lambda t:gate(t)[0],VL,VH,92)
z=O-lam*v
kv=nz(P6(z))/S0
print("Exact moved v: nonpolar outward bracket for the actual sixth-print ratio to (X-1)J6.")

def append(B,qwindow):
    CA9=B["CA"][:9]
    basis=B["B4"]
    nu=B["nu"]
    R1=B["R1"]
    M2=tr([FF,U,E(v),[-r for r in R1]])
    assert abs(det(M2)).lower()>bb("1e-5")
    sv=solve(M2,J(v))
    check(sv[-1]-kv)
    # A degree-seven scalar input cleared against the four true early selector rows.
    part=solve([[dot(L,[x**j for x in CA9])for j in range(4)]for L in basis],
               [dot(L,[x**7 for x in CA9])for L in basis])
    K=[-t for t in part]+[Z]*3+[O]
    for L in basis:check(dot(L,[ev(K,x)for x in CA9]))
    Enu=dot(nu,[ev(K,x)for x in CA9])
    def rp(t,earlier,taps):
        return taps[0]*Enu+dot(taps[1:],[ev(K,y)for y in earlier+[t]])-integ(K,t)
    actual=lambda L,C,t:dot(L,[y**7 for y in C])-t**8/8
    ra,rs=[actual(B["A"][i],B["CA"][:i+1],B["CA"][i])for i in (7,9)]
    rz=rp(v,[u],sv[:3])
    a7=ra/nz((a-O)*ev(J5,a))
    VR=[[P6(t),t*P6(t)]for t in (s,z)]
    assert bb("-1.194e-9")<det(VR)<bb("-1.193e-9")
    b7,c7=solve(VR,[rr-(t-O)*a7*ev(J5,t)for t,rr in ((s,rs),(z,rz))])
    S7=lambda X:(X-O)*a7*ev(J5,X)+(b7+c7*X)*P6(X)
    for t,y in ((a,ra),(s,rs),(z,rz)):check(S7(t)-y)
    def qdata(t):
        M3=tr([FF,U,E(v),E(t)])
        Kq=P6(O-lam*t)/S0
        sol=solve(M3,[j+Kq*r for j,r in zip(J(t),R1,strict=True)])
        return sol,Kq
    def qgate(t):return rp(t,[u,v],qdata(t)[0])-S7(O-lam*t)
    assert abs(det(tr([FF,U,E(v),E(box(*map(Q,qwindow)))]))).lower()>bb(".0360")
    q=isolate(qgate,*qwindow,66)
    xq=O-lam*q
    sq,kq=qdata(q)
    assert abs(kq).lower()>bb(".3")
    assert all(abs(t-w).lower()>bb(".06")for i,t in enumerate([Z,e,z,a,s,xq,O])
               for w in [Z,e,z,a,s,xq,O][i+1:])
    raw_rebuild=B["rebuild"]
    A_v,_=raw_rebuild(v,[u],sv[:3])
    A_q,_=raw_rebuild(q,[u,v],sq)
    c=B["CA"][:10]+[v,q,(O-e)/lam]
    check(actual(A_v,c[:11],v)-S7(z))
    check(actual(A_q,c[:12],q)-S7(xq))
    E13=lambda i:[O if i==j else Z for j in range(13)]
    D=[E13(0),E13(7),B["bb8"]+[Z]*5,nu+[Z]*4,
       E13(9),E13(10),E13(11),E13(12)]
    M=[[dot(L,[y**j for y in c])for L in D]for j in range(8)]
    assert abs(det(M)).lower()>bb("1e-8")
    rhs=[c[12]**(j+1)/(j+1)for j in range(8)]
    rr=S7(e)
    assert abs(rr).lower()>bb("1e-7")
    rhs[-1]+=rr
    last=solve(M,rhs)
    a13=[dot(last,L)for L in tr(D)]
    assert abs(a13[-1]).lower()>bb(".01")
    A=B["A"][:10]+[A_v,A_q,a13]
    for i,L in enumerate(A):
        assert len(L)==i+1
        check(sum(L,start=Z)-c[i])
    for j in range(8):check(dot(a13,[y**j for y in c])-rhs[j])
    C=[lam*y for y in c]
    AA=[[lam*x for x in L]for L in A]
    @lru_cache(None)
    def phi(T):
        if not T:return [O]*13
        return [prod(z,start=O)for z in zip(*([dot(L,phi(W))for L in AA]for W in T),strict=True)]
    F6,F7,F8=[],[],[]
    copies=(0,7,9,10,11,12)
    for n in range(1,9):
        for T in tree["trees"](n):
            v0=[p-bb(Q(n,tree["den"](T)))*y**(n-1)for p,y in zip(phi(T),C,strict=True)]
            if n<=7:
                for i in copies:check(v0[i])
            check(v0[12])
            for N,F in ((6,F6),(7,F7),(8,F8)):
                if n<=N:F.append(v0)
    assert len(F8)==200
    _,ii,_,_=form(F6,k=4)
    Fs=[F6[i]for i in ii[:4]]
    assert len(Fs)==4
    HH=[dot(L,[x*x for x in C])-x**3/3 for L,x in zip(AA,C,strict=True)]
    dv=[x**3*h for x,h in zip(C,HH,strict=True)]
    rv=[dot(L,[x**6 for x in C])-x**7/7 for L,x in zip(AA,C,strict=True)]
    sv7=[dot(L,[x**7 for x in C])-x**8/8 for L,x in zip(AA,C,strict=True)]
    av=[dot(L,dv)for L in AA]
    R6=nz(rv[9])/S0
    AH=nz(av[9])/S0
    for i in copies:
        X0=O-C[i]
        for V,t in ((rv,R6*P6(X0)),(av,AH*P6(X0)),(sv7,lam**8*S7(X0))):check(V[i]-t)
    for i in (9,10,11):nz(rv[i]);nz(av[i])
    for L in D:
        for f in Fs+[dv]:check(dot(L,f))
    M13=tr([[x**j for x in C]for j in range(9)]+Fs)
    assert form(M13)[0]==13
    dec=lambda v:solve(M13,v)[:9]
    Dd=[dec([y*x**j for y,x in zip(dv,C,strict=True)])for j in range(3)]
    assert form([P[6:]for P in Dd])[0]==3
    for V in Dd:
        for j in copies:check(ev(V,C[j]))
    def span(F,cols):
        M=tr(cols)
        k=len(cols)
        r,ii,_,jp=form(M,k=k)
        assert r==k and jp==list(range(k))
        sq=[M[i]for i in ii[:k]]
        for T in F:
            aa=solve(sq,[T[i]for i in ii[:k]])
            for L,b in zip(M,T,strict=True):check(dot(L,aa)-b)
    span(F6,Fs)
    span(F7,Fs+[dv])
    span(F8,Fs+[dv,[x*y for x,y in zip(C,dv,strict=True)],rv])
    tag=B["case"]
    print(f"Seed {tag}: q in its disjoint outward bracket, 13 literal old rows, exact old ranks 4/5/7, degree-eight decoder and six genuine BP2 evaluations.")
    print(f"Seed {tag}: all 200 old profiles; both original size-eight prints match (X-1)J6, actual size-nine seventh print matches its three-mode Jacobi target.")
    return dict(locals())

BANKS=[append(B,QB)for B,QB in zip(BBS,[
    (".26314608155",".26314608167"),(".26315865555",".26315865568"),
],strict=True)]
