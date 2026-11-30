"""Fixed Jacobi quadratic and third-clock norm census."""
from itertools import permutations
from math import prod,isqrt
D=(1,-27,225,-825,1485,-1287,429)

def root_set(p):
    return [x for x in range(p) if not sum(z*pow(x,i,p) for i,z in enumerate(D))%p]

def main():
    for p,dreceipt,nreceipt in ((1237,1003,597),(1361,1096,13)):
        assert all(p%i for i in range(2,isqrt(p)+1))
        roots=root_set(p)
        assert len(roots)==6 and D[-1]%p and 0 not in roots and 1 not in roots
        ds,ns=[],[]
        for a,t in permutations(roots,2):
            def W(j):
                return (pow(a,j+4,p)*pow(j+4,-1,p)
                        -(a+t)*pow(a,j+3,p)*pow(j+3,-1,p)
                        +a*t*pow(a,j+2,p)*pow(j+2,-1,p))%p
            w0,w1,w2,w3=map(W,range(4))
            det=(w0*w2-w1*w1)%p
            assert det
            ds.append(det)
            u=(w1*w2-w0*w3)*pow(det,-1,p)%p
            v=(w1*w3-w2*w2)*pow(det,-1,p)%p
            assert (w0*v+w1*u+w2)%p == (w1*v+w2*u+w3)%p == 0
            def add(x,y):return ((x[0]+y[0])%p,(x[1]+y[1])%p)
            def scale(k,x):return (x[0]*k%p,x[1]*k%p)
            def mul(x,y):
                return ((x[0]*y[0]-v*x[1]*y[1])%p,
                        (x[0]*y[1]+x[1]*y[0]-u*x[1]*y[1])%p)
            labels=((a,0),(t,0),(0,1),(-u%p,p-1))
            assert add(add(mul(labels[2],labels[2]),scale(u,labels[2])),(v,0))==(0,0)
            assert add(add(mul(labels[3],labels[3]),scale(u,labels[3])),(v,0))==(0,0)
            for i,j,k in permutations(range(4),3):
                if i>j: continue
                x,y,z=(labels[l] for l in (i,j,k))
                xy=mul(x,y)
                r,s=add(mul(z,add(add(mul(x,x),mul(y,y)),scale(-4,xy))),mul(xy,add(x,y)))
                norm=(r*r-u*r*s+v*s*s)%p
                assert mul((r,s),(r-u*s,-s))==(norm,0)
                assert norm,(p,a,t,i,j,k)
                ns.append(norm)
        assert len(ds)==30 and prod(ds)%p==dreceipt
        assert len(ns)==360 and prod(ns)%p==nreceipt
        print(f"split {p}: 30 determinants, product {dreceipt}; 360 norms, product {nreceipt}")
if __name__=="__main__":
    main()
