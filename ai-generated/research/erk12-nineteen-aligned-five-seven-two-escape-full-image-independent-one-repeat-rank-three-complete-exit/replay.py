from pathlib import Path
from contextlib import redirect_stdout
from io import StringIO
import sys, runpy, flint, math
base=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(base/"erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-zero-pool-both-repeat-no-cross-exit"))
from gates import aslist, irred_check

def replay(suffix):
    d="erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-"+suffix
    with redirect_stdout(StringIO()):
        return runpy.run_path(str(base/d/"replay.py"))

def make_fresh():
    C=flint.fmpq_mpoly_ctx.get(['t','d','l']);t,d,l=C.gens();I=C.constant
    CZ=flint.fmpz_mpoly_ctx.get(['t','d','l']);T,D,L=CZ.gens()
    def prim(p):
        Ds=p.to_dict();den=math.lcm(*(int(q.q)for q in Ds.values()))
        ds={k:int(v.p)*(den//int(v.q))for k,v in Ds.items()}
        g=math.gcd(*ds.values());return CZ.from_dict({k:v//g for k,v in ds.items()})
    def cv(a,b):
        R=[I(0)]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):R[i+j]+=x*y
        return R
    f=cv([I(0),I(0),I(1)],[4*t*t,-4*t,I(1)])
    h=d*(20*t-2)-t*(660*(2*t)**4-1320*(2*t)**3+900*(2*t)**2-240*(2*t)+20)
    k=(d*(d-1)+2*h)/4
    HH=cv([2*t*t,-3*t,I(1)],[d*t*t,-t*h,k])
    assert HH[0]==2*d*t**4 and HH[4]==k
    assert all(not sum(a*b**j for j,a in enumerate(HH))for b in (t,2*t))
    F=[(HH[j]if j<len(HH)else I(0))+HH[0]*v for j,v in enumerate([-1,20,-120,300,-330,132])]
    FC=[I(0)]+HH
    hf=cv([-l,I(1)],f);h3=[a-l*b for a,b in zip(FC,F)]
    ell=[1-d]+[j*(2*t)**(j-1)for j in range(2,6)]
    X=[2*l**(j-1)/(j+1)for j in range(1,6)]
    Y=[sum((l**(j-k)*ell[k-1]for k in range(2,j+1)),I(0))/(j+1)for j in range(1,6)]
    Q=[I(2)-40*l,360*l,-1200*l,1650*l,-792*l]
    def dot(a,b):return sum((v*w for v,w in zip(a,b)),I(0))
    S=[(dot(X,Q),dot(Y,Q)-ell[0]),(dot(X,hf[1:]),dot(Y,hf[1:])),(dot(X,h3[1:]),dot(Y,h3[1:]))]
    
    return [prim(S[i][0]*S[j][1]-S[i][1]*S[j][0])for (i,j)in ((0,1),(0,2),(1,2))]

def spec(P,fc,t,r):
    cs=[fc(0)for _ in range(P.degrees()[2]+1)]
    for (i,j,k),v in P.to_dict().items():cs[k]+=fc(int(v))*t**i*r**j
    return flint.fq_default_poly_ctx(fc)(cs)
def test(fc,x,y):
    f,g,h=[spec(P,fc,x,y)for P in M]
    assert (f.degree(),g.degree(),h.degree())==(4,5,4)
    assert f.gcd(g).gcd(h).degree()==0
M=make_fresh()
assert [P.degrees()for P in M]==[(6,1,4),(12,3,5),(12,2,4)]

# Reuse the exact exceptional-tap t/U/W field and the original derivative reads.
d=replay("fresh-end-sole-pair-opposite-tap-zero")
assert (d["p"],d["t0"],d["u0"],d["w0"],d["pi0"],d["piD"])==(13,5,3,6,9,2)
fc=flint.fq_default_ctx(p=13,degree=1)
test(fc,fc(5),fc(2)/fc(9))
print("nonzero opposite tap: P102 at p13 fixes t5,u3,w6,rho6; the actual fresh-prefix minors are coprime")

# Reuse the exact repeated prefix and its original L/membership u projection.
d=replay("repeated-end-first-pair-exit")
assert (d["pr"],d["T"],d["Z"],d["Lam"])==(29,17,5,28)
G,ph=d["G"],d["ph"]
assert aslist(G)==[7,28,17,13] and ph==[25,8,23,18,26]
p=29
x=flint.nmod_poly([0,1],p)
q=x*x+16*x+3
assert G==13*(x-8)*q
irred_check(q,p)
for fc,uu in [(flint.fq_default_ctx(p=p,degree=1),8),(flint.fq_default_ctx(modulus=flint.fmpz_mod_poly_ctx(p)(aslist(q))),None)]:
    uu=fc(uu)if uu is not None else fc.gen()
    rho=fc(1)+sum((fc(ph[j])*(j+1)*(2*uu)**j for j in range(1,5)),fc(0))/fc(ph[0])
    test(fc,uu,rho)
print("both extremal pairs: repeated P138 at p29 fixes t17,z5,lambda28; two opposite fresh u orbits, both rejected")
print("the two remaining rank-three one-repeat extremal-pair cases are impossible")
