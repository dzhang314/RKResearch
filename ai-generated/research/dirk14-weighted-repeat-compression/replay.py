"""Literal weighted compression of the certified 21-stage DIRK witness."""
import itertools
import sys
from math import prod
from pathlib import Path

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"dirk14-twenty-one-restored"))
import real21 as source
from flint import arb as B

PAIR=(17,19)

def compress(A,w,keep):
    i,j=PAIR
    assert keep in PAIR
    drop=j if keep==i else i
    ids=[k for k in range(len(w)) if k!=drop]
    total=source.nz(w[i]+w[j])
    average=[(w[i]*a+w[j]*b)/total for a,b in zip(A[i],A[j])]
    C=[]
    for k in ids:
        row=average if k==keep else A[k]
        C.append([row[q] if q!=keep else row[i]+row[j] for q in ids])
    b=[w[k] if k!=keep else total for k in ids]
    return C,b

def build():
    A,w=source.build()
    c=[sum(row,B(0)) for row in A]
    i,j=PAIR
    assert 0 in c[i]-c[j]
    assert 0 in w[i]-w[j]
    assert 0 not in w[i]
    # The certified restore changes no entry in this three-row block.
    r=B("7/5")
    assert 0 in A[19][18]*w[19]/(w[18]*(1-c[19]))-r**3/(6*(r-1))
    assert 0 in A[18][17]*w[18]/(w[17]*(1-c[19]))+1/(3*r*(r-1))
    built=[]
    for a in PAIR:
        C,b=compress(A,w,a)
        x=[1-sum(row,B(0)) for row in C]
        assert len(C)==len(b)==20
        for k in range(20):
            for l in range(k+1,20):
                if (k,l)==(17,18):
                    assert 0 not in C[k][l]
                else:
                    assert C[k][l].is_zero()
        assert 0 not in C[18][17]
        for p in range(3):
            for col in range(20):
                assert 0 in source.dot([w0*y**p for w0,y in zip(b,x)],
                    [row[col] for row in C])-b[col]*x[col]**(p+1)/(p+1)
        bush=source.nz(15*source.dot(b,[(1-t)**14 for t in x])-1)
        print("merge at original row",a,"upper tap",C[17][18].str(12),
              "cycle",C[18][17].str(12),"defect",bush.str(19),flush=True)
        built.append((C,b,x))
    print("Both chronologies: 20 rows, exactly one upper entry, one nonzero 2-cycle.")
    return built

def rooted(A,bw):
    n0=len(bw)
    ids=[[]]
    col=[]
    dens=[]
    for n in range(1,15):
        ids.append([])
        for p in source.parts(n-1):
            for group in itertools.product(*[itertools.combinations_with_replacement(
                ids[j],p.count(j)) for j in sorted(set(p))]):
                t=tuple(u for k in group for u in k)
                v=[B(1)]*n0
                for u in t:
                    v=[a*z for a,z in zip(v,col[u])]
                density=n*prod(dens[u] for u in t)
                assert 0 in density*source.dot(v,bw)-1,(n,t)
                ids[n].append(len(dens))
                dens.append(density)
                col.append([source.dot(row,v) for row in A] if n<14 else None)
        print("compressed literal order",n,"enclosures",len(ids[n]),flush=True)
    assert len(dens)==53272

if __name__=="__main__":
    result=build()
    if "--all-trees" in sys.argv:
        rooted(*result[0][:2])
