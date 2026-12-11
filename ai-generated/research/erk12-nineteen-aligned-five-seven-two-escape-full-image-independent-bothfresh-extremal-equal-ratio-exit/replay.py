from pathlib import Path
from contextlib import redirect_stdout
from io import StringIO
import runpy, sys, math, flint
base=Path(__file__).resolve().parent.parent
prefix="erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-"
sys.path.insert(0,str(base/(prefix+"zero-pool-both-repeat-no-cross-exit")))
from gates import aslist, prim_uni, m2u, fm, verify_patterns
with redirect_stdout(StringIO()):
    data=runpy.run_path(str(base/(prefix+"bothfresh-extremal-equal-half-exit")/"replay.py"))
L,U=data["L"],data["A0"]
CZ=flint.fmpz_mpoly_ctx.get(['a','s','p']);A,S,P=CZ.gens()
def prim(q):return q//math.gcd(*map(int,q.to_dict().values()))if q else q
def uni(q):
    assert all(not any(k[1:])for k in q.to_dict())
    return prim_uni(flint.fmpz_poly([int(q.to_dict().get((i,)+(0,)*(len(q.degrees())-1),0))for i in range(q.degrees()[0]+1)]))
cy={}
for(i,j,k,l),v in L.to_dict().items():cy[(i,j,k+l)]=cy.get((i,j,k+l),0)+int(v)
assert all(cy.get((j,i,k),0)==v for(i,j,k),v in cy.items())
pow_sum=[CZ.constant(2),S]
for i in range(2,9):pow_sum.append(S*pow_sum[-1]-P*pow_sum[-2])
W=prim(sum(v*A**k*P**j*(pow_sum[i-j]if i>j else 1)for(i,j,k),v in cy.items()if i>=j))
X,Y=W.derivative('s'),W.derivative('p')
assert (W.degrees(),X.degrees(),Y.degrees())==((6,4,4),(6,3,3),(6,3,3))
R0=[CZ.constant(1),CZ.constant(0)];R1=[CZ.constant(0),CZ.constant(1)]
for j in range(2,11):
    R0.append(S*R0[-1]-P*R0[-2]);R1.append(S*R1[-1]-P*R1[-2])
U0=prim(sum(int(v)*A**j*R0[i]for(i,j),v in U.to_dict().items()))
U1=prim(sum(int(v)*A**j*R1[i]for(i,j),v in U.to_dict().items()))
assert (U0.degrees(),U1.degrees())==((10,8,5),(10,9,4))
projs=[prim(p.resultant(q,'p'))for p,q in [(W,X),(W,Y),(X,Y),(W,U0),(W,U1)]]
assert [q.degrees()for q in projs]==[(42,12,0),(42,12,0),(36,9,0),(70,36,0),(64,36,0)]
ar=[uni(projs[i].resultant(projs[j],'s'))for i,j in [(0,1),(0,2),(1,2)]]
assert [q.degree()for q in ar]==[1008,810,810]
g=ar[0].gcd(ar[1]).gcd(ar[2])
fac=g.factor()[1]
P12=[prim_uni(q)for q,e in fac if q.degree()==12 and e==1]
assert len(P12)==2
P12.sort(key=lambda q:sum(x.degree()==1 for x,e in fm(q,13).factor()[1]),reverse=True)
P84=next(prim_uni(q)for q,e in fac if q.degree()==84 and e==1)
x=flint.fmpz_poly([0,1]);P2=x*x-2*x-2
assert g==prim_uni(x**348*(x-1)**3*(x-5)**51*P2**3*P12[0]*P12[1]*P84)
print('equal normalized ratios: exact cross a-projections 1008,810,810 with degree-516 common gcd')
verify_patterns(P12[0],[(13,[1,4,7]),(17,[1,1,2,8]),(19,[2,3,3,4]),(29,[2,10])])
verify_patterns(P12[1],[(13,[3,3,6]),(17,[3,4,5]),(59,[2,2,8])])
verify_patterns(P84,[(17,[2,2,3,4,10,18,18,27]),(19,[1,3,5,18,19,38]),(23,[8,9,15,52]),(29,[1,2,4,28,49])])
verify_patterns(P2,[(17,[2])])
for F,pr,a,ds in [(P12[0],17,13,[12,12,9,36,36]),(P12[1],19,14,[11,11,8,36,36]),
                   (P84,19,12,[12,12,9,36,36]),(P2,13,10,[-1,12,9,27,36])]:
    f=fm(F,pr);assert f.degree()==F.degree() and f(a)==0 and f.derivative()(a)!=0
    H=[m2u(h,pr,1,{0:a,2:0})for h in projs]
    assert [q.degree()for q in H]==ds
    assert any(v.degree()==h.degrees()[1]for v,h in zip(H,projs))
    r=H[0]
    for h in H[1:]:r=r.gcd(h)
    assert r.degree()==0
print('both degree12 fields, degree84 field, and quadratic field: unit S leaders and original residue gcds one')

# a=5 is a genuine degree drop. Recompute the formal resultants after specialization.
D=flint.fmpz_mpoly_ctx.get(['s','p'])
def s5(Q):
    ds={}
    for(i,j,k),v in Q.to_dict().items():ds[j,k]=ds.get((j,k),0)+int(v)*5**i
    return prim(D.from_dict(ds))
H0,H1,H2=map(s5,(W,X,Y))
assert [h.degrees()for h in (H0,H1,H2)]==[(3,3),(2,2),(2,2)]
S0=[uni(P.resultant(Q,'p'))for P,Q in [(H0,H1),(H0,H2),(H1,H2)]]
assert [q.degree()for q in S0]==[6,6,4] and S0[0].gcd(S0[1]).gcd(S0[2]).degree()==0
print('a=5 degree drop: original specialized cross resultants 6,6,4 have exact gcd one')
print('bothfresh both-extremal with equal normalized pair ratios is impossible')
