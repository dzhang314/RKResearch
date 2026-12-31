"""Euler extrapolation control: exact high-order Euclidean norms."""
from aggregate import *
from time import perf_counter
import json

def euler_extrapolation(p):
    # Combine p equally spaced Euler substep paths, merging their origin.
    A=[[]];b=[Q(0)]
    for k in range(1,p+1):
        w=Q(k**(p-1),prod(k-j for j in range(1,p+1) if j!=k))
        b[0]+=w/k
        start=len(b)
        for j in range(1,k):
            row=[Q(0)]*len(b);row[0]=Q(1,k)
            for i in range(start,len(b)):row[i]=Q(1,k)
            A.append(row);b.append(w/k)
    return A,b

def main():
    import sys
    p=int(sys.argv[1]) if len(sys.argv)>1 else 20
    A,b=euler_extrapolation(p)
    result={"p":p,"stages":len(b)}
    for scaled in (False,True):
        start=perf_counter()
        e,n=aggregate(A,b,p+1,scaled)
        assert all(x==0 for x in e[:p]) and e[p]>0
        result["conventional" if scaled else "relative"]={"enumerated_small_trees":n,"principal_squared":str(e[p])}
        print(p,len(b),scaled,n,"seconds",perf_counter()-start,flush=True)
        Path(__file__).with_name(f"extrapolation-{p}.json").write_text(json.dumps(result,indent=2)+"\n")

if __name__=="__main__":main()
