"""Exact stage/cancellation frontier for modified-midpoint extrapolation."""
from compare_high_order import *
from functools import cache

def weights(js):
    squares=[j*j for j in js];m=len(js)
    return [Q(x**(m-1),prod(x-y for y in squares if y!=x)) for x in squares]

def bnorm(js,w):
    # k=2j, positive branch weights, merging the common initial stage.
    origin=[v/(4*j) for j,v in zip(js,w)]
    return sum(abs(v)-abs(a) for v,a in zip(w,origin))+abs(sum(origin))

def grids(m,budget):
    def rec(prefix,lo,left,b):
        if not left:
            yield tuple(prefix);return
        hi=(b-left*(left-1)//2)//left
        for j in range(lo,hi+1):
            yield from rec(prefix+[j],j+1,left-1,b-j)
    return rec([],1,m,budget)

def frontier(p):
    m=p//2;limit=(1+(p*(p-1))//2-1)//2
    best={};count=0
    for js in grids(m,limit):
        cost=sum(js);w=weights(js);val=bnorm(js,w);count+=1
        if cost not in best or val<best[cost][0]:best[cost]=(val,js)
    hull=[];record=None
    for cost in sorted(best):
        l,js=best[cost]
        if record is None or l<record:
            record=l
            hull.append({"stages":2*cost+1,"j":js,"b_l1":str(l),
                         "principal_ratio":str(Q(prod(range(1,m+1)),prod(js))**2)})
    print(p,count,len(hull),hull[0],hull[-1],flush=True)
    return {"candidates":count,"frontier":hull}

def verify_profiles():
    # Independent exact enumeration at small orders and two different grids.
    checks=0
    for p in (2,4,6,8):
        m=p//2;js=tuple(range(1,m+1));other=tuple(range(2,m+2))
        A,b=midpoint_extrapolation(p,js);C,d=midpoint_extrapolation(p,other)
        ratio=Q(prod(js),prod(other))**2
        for n in range(1,p+2):
            for t in direct_shapes(n):
                r=np.array(b+[Q(-1)],dtype=object)@tree_features(augmented(A),t,False)[0]
                z=np.array(d+[Q(-1)],dtype=object)@tree_features(augmented(C),t,False)[0]
                assert (r==z==0) if n<=p else z==ratio*r,(p,t,r,z)
                checks+=1
    print("exact individual tree profile comparisons",checks,flush=True)
    return checks

def main():
    checks=verify_profiles();out={"tree_checks":checks}
    for p in (12,16,20):
        out[str(p)]=frontier(p)
        dump_panel(Path(__file__).with_name("midpoint-grid-frontier.json.gz"),out)
if __name__=="__main__":main()
