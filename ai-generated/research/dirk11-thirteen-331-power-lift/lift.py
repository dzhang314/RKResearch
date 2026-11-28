"""Exact fixed-support lifting and all-tree verification in characteristic 331^k."""
import argparse
import json
from math import prod
from pathlib import Path

P, N = 331, 13
HERE = Path(__file__).resolve().parent
BASE = HERE.parent / "dirk11-thirteen-f331-k3" / "tableau.json"

def catalogue():
    degree, children, factorial = [1], [()], [1]
    counts = [1]
    for n in range(2, 12):
        cap = len(degree)
        def partitions(start, left):
            if left == 0:
                yield ()
            else:
                for j in range(start, cap):
                    if degree[j] > left:
                        break
                    for tail in partitions(j, left-degree[j]):
                        yield (j,) + tail
        for t in partitions(0, n-1):
            degree.append(n)
            children.append(t)
            factorial.append(n * prod(factorial[j] for j in t))
        counts.append(len(degree)-cap)
    assert counts == [1,1,2,4,9,20,48,115,286,719,1842]
    return children, factorial, counts

TREES, FACT, COUNTS = catalogue()
origin = json.loads(BASE.read_text())
A0, B0 = origin["A"], origin["b"]
POS = [(i,j) for i in range(N) for j in range(N) if A0[i][j]]
BPOS = [i for i in range(N) if B0[i]]
BASE_DIGITS = [A0[i][j] for i,j in POS] + [B0[i] for i in BPOS]

def unpack(x):
    a, b = [[0]*N for _ in range(N)], [0]*N
    for (i,j), t in zip(POS,x):
        a[i][j] = t
    for i,t in zip(BPOS,x[len(POS):],strict=True):
        b[i] = t
    return a,b

def defects(x, m):
    a,b = unpack(x)
    rows = [[(j,v) for j,v in enumerate(r) if v] for r in a]
    acts, out = [], []
    for ch,g in zip(TREES,FACT,strict=True):
        v = [prod(acts[j][i] for j in ch)%m for i in range(N)]
        out.append((g*sum(b[i]*v[i] for i in BPOS)-1)%m)
        acts.append([sum(z*v[j] for j,z in row)%m for row in rows])
    return out

def inverse(a):
    n=len(a)
    z=[r[:]+[int(i==j) for j in range(n)] for i,r in enumerate(a)]
    for j in range(n):
        u=next(i for i in range(j,n) if z[i][j])
        z[j],z[u]=z[u],z[j]
        t=pow(z[j][j],-1,P)
        z[j]=[(t*v)%P for v in z[j]]
        for i in range(n):
            if i!=j and (t:=z[i][j]):
                z[i]=[(v-t*w)%P for v,w in zip(z[i],z[j],strict=True)]
    return [r[n:] for r in z]

def lift(n):
    assert len(POS)==79 and len(BPOS)==7
    baseline = defects(BASE_DIGITS,P*P)
    assert all(v%P==0 for v in baseline)
    cols=[]
    for j in range(len(BASE_DIGITS)):
        x=BASE_DIGITS[:]; x[j]+=P
        cols.append([((u-v)%(P*P))//P for u,v in zip(defects(x,P*P),baseline,strict=True)])
    jac=list(map(list,zip(*cols,strict=True)))
    basis, indices = {},[]
    for i,row in enumerate(jac):
        r=row[:]
        for j,z in sorted(basis.items()):
            if (t:=r[j]):
                r=[(v-t*w)%P for v,w in zip(r,z,strict=True)]
        j=next((j for j,v in enumerate(r) if v),None)
        if j is not None:
            t=pow(r[j],-1,P)
            basis[j]=[t*v%P for v in r]
            indices.append(i)
        if len(indices)==len(BASE_DIGITS):
            break
    assert len(indices)==86
    inv=inverse([jac[i] for i in indices])
    print("rooted counts",COUNTS,"jacobian rank",len(indices),flush=True)
    print("1-based pivot rows", [i+1 for i in indices],flush=True)
    x=BASE_DIGITS[:]
    m=P
    for k in range(1,n):
        nxt=m*P
        vals=defects(x,nxt)
        assert all(v%m==0 for v in vals)
        rhs=[(-vals[i]//m)%P for i in indices]
        delta=[sum(a*b for a,b in zip(row,rhs,strict=True))%P for row in inv]
        x=[v+m*t for v,t in zip(x,delta,strict=True)]
        failed=next((i for i,v in enumerate(defects(x,nxt)) if v),None)
        if failed is not None:
            raise ValueError(f"no fixed-support extension to exponent {k+1}; tree {failed+1}")
        m=nxt
        if k==1:
            a,_=unpack(x)
            c2,c5=sum(a[1])%m,sum(a[4])%m
            assert (c2,c5)==(83259,25003)
            print("physical clocks 2 and 5 mod 331^2:",c2,c5,flush=True)
    return x

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--exponent",type=int,default=32)
    parser.add_argument("--output",type=Path)
    args=parser.parse_args()
    assert args.exponent>=1
    x=lift(args.exponent)
    m=P**args.exponent
    a,b=unpack(x)
    c=[sum(r)%m for r in a]
    defect=(12*sum(w*pow(y,11,m) for w,y in zip(b,c,strict=True))-1)%m
    assert defect%P==125 and a[0][0]==0 and a[1][1]%P==89
    out=dict(prime=P,exponent=args.exponent,characteristic=m,stages=N,
             order=11,A=a,b=b,c=c,bush12_defect=defect)
    print("all",len(TREES),"conditions at each exponent through",args.exponent,
          "; bush residue",defect%P,flush=True)
    if args.output:
        args.output.write_text(json.dumps(out,separators=(",",":"))+"\n")
if __name__ == "__main__":
    main()
