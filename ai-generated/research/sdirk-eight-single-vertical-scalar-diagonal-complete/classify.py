"""Classify the scalar common-point variety, not the set of order-eight tableaux.

Exact integer polynomial identities give a section over the whole diagonal
locus. Descartes subdivisions and a separate rational Sturm chain count roots.
"""
from pathlib import Path
from functools import reduce
from hashlib import sha256
from importlib.util import spec_from_file_location,module_from_spec
from flint import fmpz_poly as Z,fmpq_poly as Q
import os,sys,json
sys.dont_write_bytecode=True
from project import det
R=Path(os.environ.get("RK_RESEARCH_DIR",Path(__file__).resolve().parent.parent))
P=R/"sdirk-eight-depth-nine-no-vertical-ends"/"pencil.py"
assert sha256(P.read_bytes()).hexdigest()=="55f68b3cececd462a680ab6800828cdb8a428539418758d9fc47085654b3cea7"
spec=spec_from_file_location("original",P);E=module_from_spec(spec);spec.loader.exec_module(E)
X=Z([0,1])
def signchanges(a):
    s=[x>0 for x in a if x]
    return sum(x!=y for x,y in zip(s,s[1:]))
def shiftone(p):
    w=[]
    for c in p[::-1]:
        w=[z+(w[i-1] if i else c) for i,z in enumerate(w)]+([w[-1]] if w else [c])
    return w
def descartes(p):
    stack=[p];n=splits=0
    while stack:
        q=stack.pop();v=signchanges(q)
        if v<2:n+=v;continue
        assert sum(q)!=0
        stack.extend((shiftone(q),shiftone(q[::-1])));splits+=1
    return n,splits
def sturm(P):
    s=[Q(P),Q(P.derivative())]
    while True:
        r=-(s[-2]%s[-1])
        if not r:break
        u=r.numer();s.append(Q(u//u.content()))
    assert s[-1].degree()==0
    return [signchanges([(-1)**f.degree()*f.leading_coefficient()for f in s]),
            signchanges([f[0]for f in s]),signchanges([f.leading_coefficient()for f in s])]
def phase(u,rec,D):
    M=[[Z([])]*j+[Z(q)for q in r]+[Z([])]*(3-j)for r in rec["sextics"]for j in range(4)]
    A=[M[i]for i in rec["minors"][0]["rows"]]
    raw=[(-1)**j*det([r[:j]+r[j+1:]for r in A])for j in range(10)]
    G=reduce(lambda a,b:a.gcd(b),raw)
    w=[x//G for x in raw]
    if w[0].leading_coefficient()<0:w=[-x for x in w]
    assert all(sum(a*b for a,b in zip(r,w))==0 for r in M)
    # Coprime coordinates make the vector nowhere zero even away from D.
    assert w[0].gcd(w[1]).degree()==0
    # The two previously checked explicit nine-minors certify rank >=9 off g=0.
    p,q=([Z(t["primitive"])for t in rec["minors"]]);e=min(z["valuation"]for z in rec["minors"])
    assert p.gcd(q)==X**e
    assert all(v.gcd(D).degree()==0 for v in (raw[0],w[0],w[1],w[1]-w[0],w[1]-2*w[0],D.derivative(),X))
    js=[w[0]*w[i+1]-w[1]*w[i]for i in range(1,9)]
    assert all(j%D==0 for j in js)
    for row in rec["sextics"]:
        assert sum(Z(c)*w[1]**i*w[0]**(6-i)for i,c in enumerate(row))%D==0
    f=E.build(E.g,u,E.v,E.a)[0]
    def clear(F,a):
        n=int(F.degrees()[1]);m=int(F.degrees()[0]);ks=F.to_dict()
        return sum(Z([ks.get((i,j,a),0)for i in range(m+1)])*w[1]**j*w[0]**(n-j) for j in range(n+1))
    slope,intercept=clear(f[0],1),clear(f[0],0)
    assert slope.gcd(D).degree()==0
    for eq in f[1:]:assert (clear(eq,0)*slope-clear(eq,1)*intercept)%D==0
    minors=[w[5]*w[7]-w[6]*w[6],w[5]*w[8]-w[6]*w[7]]
    prim=[f//f.content()for f in minors]
    assert prim[0].gcd(prim[1])==X**4*D
    coeff=list(map(int,D));pos=descartes(coeff);neg=descartes([(-1)**i*v for i,v in enumerate(coeff)])
    a,b,c=sturm(D)
    assert (a-b,b-c)==(neg[0],pos[0])
    print("phase",u,"all 12 exact rows annihilate the primitive kernel; W0,W1 degrees",w[0].degree(),w[1].degree(),"; two Hankel minors have primitive gcd g^4 D")
    print("phase",u,"all inverse divisors coprime, all eight first-row Hankel minors and all three cleared sextics divisible by D; strict slope numerator degree",slope.degree(),"; other two original affine gates vanish exactly")
    print("phase",u,"degree",D.degree(),"squarefree; Sturm variations",a,b,c,"at -infinity, 0, +infinity; Descartes negative/positive counts",neg[0],pos[0],"with splits",neg[1],pos[1])
if __name__=="__main__":
    H=R/"sdirk-eight-nine-chain-single-vertical-unique-parameters"/"minors.json"
    C=R/"sdirk-eight-depth-nine-no-vertical-ends"/"controls.json"
    assert sha256(H.read_bytes()).hexdigest()=="338f4802109382a26fba7493131be6edabbea21311dd87d96c43a56e018143cc"
    assert sha256(C.read_bytes()).hexdigest()=="3d451c1ea3e0c156b0bd76afa383e65923b0d1c2ac1aec658c42ebb747f8f037"
    for r in json.loads(H.read_text()):
        u=r["x"];d=Z(next(k["field"]for k in json.loads(C.read_text())if k["kind"]=="single"and k["u"]==u))
        phase(u,r,d)
