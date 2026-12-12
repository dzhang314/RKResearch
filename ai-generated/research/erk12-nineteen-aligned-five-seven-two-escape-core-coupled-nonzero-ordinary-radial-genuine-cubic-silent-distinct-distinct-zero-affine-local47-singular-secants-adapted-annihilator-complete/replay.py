from pathlib import Path
from hashlib import sha256
from json import loads
from itertools import combinations
from sympy import QQ
from sympy.polys.rings import ring as qring
base=Path(__file__).resolve().parent.parent
pins=loads("[[\"erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-secants-physical-tenth-narrowing\",\"88ae247333ac71690eb9a8e739cef0b398b07a067e70d49cd056cdac11d4fa78\"],[\"erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-secants-physical-head-narrowing\",\"f30f3a6542293cc32ce02af8ea702a598ebe4aa8fcbb8c86920314fd8fda6eb9\"],[\"erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-prefix-gate\",\"9e9b08155e8ca879abcf8be11a94992a067c48a5e418a2a65472da392502dfaa\"],[\"erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-twelfth-hermite\",\"ffe23d6f307d5e6c7b054919327d576a3b4ef99b567d1df1555a8ae23c2f795e\"],[\"erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-generic-finite-scales\",\"7452359a978a0ffa796766fa828603f42c67e7065e08f25fd7b9268b2109e5d9\"]]")
for d,h in pins:
    assert sha256((base/d/'SHA256SUMS').read_bytes()).hexdigest()==h,d
tt=base/pins[0][0]/'replay.py'
assert sha256(tt.read_bytes()).hexdigest()=="635e30e7237aadcc4894278a41aaeaa70a8437a57cd347b51b38937d0a4d5661"
raw=tt.read_text()
raw=raw.split("for r,hh,v,dh,dy,zs,sig,dt,dr,det0,us,lead0,sq0,lead2,head2,tap2 in cases:",1)[0]
changes=[
  ("    dn=[]\n    for i","    dn=[];outfits=[]\n    for i"),
  ("ss=lambda X:X**6/6 if i==0 else X*0","ss=lambda X,i=i:X**6/6 if i==0 else X*0"),
  ("        J=R.from_dict({(j,):c for j,c in enumerate(ji)})","        J=R.from_dict({(j,):c for j,c in enumerate(ji)})\n        outfits.append((ss,J,li,ell))"),
  ("(dnear,dfar,dn)\n","(dnear,dfar,dn,outfits)\n"),
]
for a,b in changes:
    assert raw.count(a)==1,a
    raw=raw.replace(a,b)
G={'__file__':str(tt)}
exec(compile(raw,str(tt),'exec'),G)
setup,cases,K=G['setup'],G['cases'],G['K']
f,wh,W0,bb,gg,det=map(G.__getitem__,('f','wh','W0','bb','gg','det'))
dot=G['dot']
R0,X,V=qring('X,V',QQ)
qb=[QQ(0),QQ(-5),QQ(5),QQ(5,4),QQ(-5,4)]
assert (X-1)*V-dot(qb,bb(X,V))==5*(X-2)*(V-f(X))/4
assert dot(qb,gg(X,V))==W0(X,V)
print('exact normalized paid driver identities verified')

for r,hh,v,dh,dy,zs,sig,dt,dr,det0,us,lead0,sq0,lead2,head2,tap2 in cases:
    print('adapted actual lower annihilator read',r,zs,head2,flush=True)
    R,x,D,N,P,mm,B10,rows,quo,(_,_,_,outfits)=setup(K,r,hh,v,dh,dy)
    sig,dt,dr,zs=map(K,(sig,dt,dr,zs));r0=K(r)
    Db=(dt+dr*zs)/sig
    Nb=-K((31 if r==8 else 16)*42)*K(2-r)/r0
    gam=K(20 if r==8 else 35)
    lt=(Db*K(head2)-Nb)/(3*gam*K(head2))
    assert lt==K(27)
    print('true lambda/sigma residue',lt,flush=True)
    def adv(p,q,rw,v):
        w=P-mm*v
        xs=[p.get((i,),K.zero)for i in range(1,6)]
        vv=[q.get((i,),K.zero)for i in range(3)]
        G=[ss(x)+J*v+(ll+(x-2)*ell)*w for ss,J,ll,ell in outfits]
        b=gg(x,v)
        return b[0]*xs[0]+b[1]*xs[1]+b[2]*xs[2]+b[4]*xs[3]+b[3]*(vv[0]+vv[1])+G[0]*xs[4]+G[1]*vv[2]+G[2]*rw+w*(vv[1]-xs[3]/5)
    p=-W0(x,K.zero);q=W0(x,K.zero)-W0(x,K.one)
    gl=[]
    for V in (K.zero,K.one):
        cb=(x-2)*(N-D*V)/12
        Ab=adv(p,q,K.one,V)
        La=-(x-2)*f(x);Lb=x-2
        assert adv(La,Lb,K.zero,V)==4*cb/5
        assert adv(x*La,x*Lb,K.zero,V)==4*(x*cb-Ab)/5
        Lg=Ab+((x-2)*cb-Ab)*4*lt/5
        gl.append(Lg)
    assert gl[1](K.one)==K.zero and gl[0](K(2))==K.zero and gl[1](K(2))==K.zero
    H=-quo(gl[0],x-2); I=quo(gl[1]-gl[0],x-2)
    assert H==13*x**5+7*x**4+4*x**3+44*x*x+19*x+25
    assert I==4*x*x+17*x+44 and H.gcd(I)==x-2
    print('adapted true lower H,I; reduced gcd only',H,I,H.gcd(I),flush=True)
    zz=x*33
    phi=132*zz**7/7-330*zz**6/6+300*zz**5/5-120*zz**4/4+20*zz**3/3-zz**2/2
    theta=(x-K.one/K(33))*phi
    inv,_,d=theta.gcdex(P.monic())
    assert d==R.one
    mod=P.monic()
    L=((x-2)*H*inv)%mod
    m=[[((L*x**j)%mod).get((i,),K.zero)for j in range(3)]for i in range(1,5)]
    minors=[det([m[j]for j in ix],K.one)for ix in combinations(range(4),3)]
    assert minors==[K(q)for q in (33,31,5,22)]
    assert all(q!=K.zero for q in minors)
    print('adapted genuine zero-affine rank minors',list(map(int,minors)),flush=True)
print('both singular secant residue discs fail the paid genuine-global-identity and exact-coprime chart')
