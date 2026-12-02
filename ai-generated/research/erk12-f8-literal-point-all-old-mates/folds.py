"""Independent exact rational check of every ordering of the signed folds."""
from fractions import Fraction as F
from itertools import permutations

nF=8
nR=17
N=nF+nR
Z,O=F(0),F(1)
q=(F(1,7),F(3,5),Z)
wx=(F(3,7),F(-2,9),F(5,6))
labels=[Z,F(1,7),F(3,5),F(1,11),F(2,11),F(3,11),F(4,11),F(5,11),F(6,11),F(7,11),O]

def row_checks(pos):
    # T=0, two mates and seven other sites among ten active positions.
    active=[None]*10
    for i, t in zip(pos,q):
        active[i]=t
    probe=iter(t for t in labels if t not in q and t!=O)
    active=[next(probe) if t is None else t for t in active]
    y=list(q[-1:]+q[:2])*2+active+[O]
    w=list(wx)+[-t for t in wx]+[F((i+1)*(-1)**i,19) for i in range(11)]
    L=[[Z]*nR for _ in range(nR)]
    L[1][0]=y[1]
    L[2][1]=F(17,29)
    L[2][0]=y[2]-L[2][1]
    for j in range(3,6):
        L[j][:]=L[j-3][:]
    for j in range(6,nR):
        for k in range(1,j):
            L[j][k]=F((k+3)*(j+1)*(-1)**(j+k),29)
        L[j][0]=y[j]-sum(L[j],Z)
    # Actual signed equality remains true on every initial common old probe,
    # including rows with nonzero taps in the final silent-donor recipient.
    S=[r[:] for r in L]
    pairs={3:6+pos[2],4:6+pos[0],5:6+pos[1]}
    for i,m in pairs.items():
        for j in range(i+1,nR):
            shift=w[i]*S[j][m]/w[m] - S[j][i] if j>m else -S[j][i]
            S[j][i]+=shift
            S[j][i-3]-=shift
            assert S[j][i]/w[i]==(S[j][m]/w[m] if j>m else Z)
    for j in range(nR):
        assert sum(S[j])==y[j] and not any(S[j][j:])
        for i in pairs:
            assert S[j][i]+S[j][i-3]==L[j][i]+L[j][i-3]
    X=[O-t for t in y]
    r=lambda i:N-1-i
    # An arbitrary forward polynomial linear map whose constant coefficients
    # give the literal forward-origin evaluation. All fold equations use
    # no coefficients of it besides that and the literal terminal row.
    D=[[int(j==0) for j in range(nF)]]+[
        [F((-1)**(k+j)*(j+k+3),13) for j in range(nF)] for k in range(1,5)
    ]
    E=lambda t:[sum(a*t**k for k,a in enumerate(col)) for col in zip(*D)]
    I=lambda t:[sum(a*t**(k+1)/F(k+1) for k,a in enumerate(col)) for col in zip(*D)]
    A=[[Z]*N for _ in range(nF)]
    A[nF-1][:nF]=I(X[-2])
    # Zero of self coefficient is required by literal strict forward row;
    # adjust it arbitrarily using the x-dependent scalar.
    rho=X[-2]
    D[1][-1]-=A[nF-1][nF-1]*2/rho**2
    A[nF-1][:nF]=I(rho)
    assert A[nF-1][nF-1]==0
    for i in reversed(range(nR)):
        vv=I(X[i])+[Z]*nR
        for j in range(i+1,nR):
            t=w[j]*S[j][i]/w[i]
            vv[r(j)]+=t
            vv[:nF]=[g-t*h for g,h in zip(vv[:nF],E(X[j]))]
        assert not any(vv[r(i):])
        A.append(vv)
    for i,j in pairs.items():
        assert A[r(i)]==A[r(j)]
    assert A[r(16)]==A[0]
    Folds={r(i):r(j) for i,j in pairs.items()}
    Folds.update({r(16):0,r(15):nF-1})
    live=[]; idx={}
    for i,row in enumerate(A):
        fold=Folds.get(i)
        out=[Z]*len(live)
        for j in range(i):
            out[idx[j]]+=row[j]
        if fold is None:
            idx[i]=len(live)
            live.append(out)
        else:
            idx[i]=j=idx[fold]
            assert out==live[j]+[Z]*(len(live)-j)
    assert [len(row) for row in live]==list(range(20))
    return int(r(15) in [r(j) for j in pairs.values()])

cnt=triples=0
for p in permutations(range(10),3):
    if p[2]==9: # the separate active zero is not the matched final horizon
        continue
    triples+=row_checks(p)
    cnt+=1
assert (cnt,triples)==(648,144)
print('All 648 guarded placements: literal 25→20 signed/full-row folds, 144 three-way endpoint merges')
