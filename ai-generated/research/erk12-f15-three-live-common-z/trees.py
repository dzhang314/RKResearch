"""Two independent complete original rooted-tree censuses for the literal rows."""
from tableau import build,ar,O,zr,dot
from rooted import graft,multi,phi_stage,phi_vec,key,density

def run(name,make,calc):
    A,b,data=build()
    T=make(12);phi=calc(A)
    n0=0
    for n in range(1,13):
        bad=[]
        for t in T[n]:
            err=dot(b,phi(t))-O/density(t)
            if 0 in err:zr(err)
            else:bad.append((key(t),err))
        if n<=10:
            assert not bad
            n0+=len(T[n])
        else:
            assert bad
            first=min(bad,key=lambda v:v[0])
            print(name,"size",n,"disjoint failures",len(bad),"first",first[0],first[1].str(20))
    assert n0==1205
    print(name,n0,"size<=10 enclosing zero; exact proof is the marked-root induction")

if __name__=="__main__":
    run("graft + scalar",graft,phi_stage)
    run("multisets + vectors",multi,phi_vec)
