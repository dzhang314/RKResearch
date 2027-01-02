"""Implement the exact two-moment correction as an affine residual sum."""
from two_moment_repair_probe import *

def solve_affine(data,sys,T,N,q,i,j):
    aa,c,bb=data
    with mp.workprec(q):
        name,y0,f,exact=sys
        y=list(map(mp.mpf,y0));h=mp.mpf(T)/N
        L,U=c[i],c[j]
        assert U>L
        for n in range(N):
            k=[]
            for a,row in enumerate(aa):
                Y=[z+h*sum(w*k[r][d] for r,w in row) for d,z in enumerate(y)]
                k.append(f((n+c[a])*h,Y))
            z=[]
            for d,yd in enumerate(y):
                base=k[i][d];slope=(k[j][d]-base)/(U-L)
                z.append(yd+h*(base+(mp.mpf(1)/2-L)*slope+
                    sum(w*((v[d]-base)-(c[a]-L)*slope) for a,(w,v) in enumerate(zip(bb,k)) if a not in (i,j))))
            y=z
        return y

def main():
    tables={}
    for file in FILES:
        for label,o in json.loads(file.read_text()).items():tables[label]=algebraic_table(o,1024)
    tables.update({"Euler":euler_extrapolation(12),"midpoint":midpoint_extrapolation(12),
                   "midpoint-low-B":midpoint_extrapolation(12,(1,2,3,4,6,17))})
    prior=json.loads(gzip.decompress((HERE/"two-moment-repair-p12.json.gz").read_bytes()))
    rows=[]
    with mp.workprec(1024):
        T=mp.mpf(1)/8;W=268
        systems=test_systems()+extra_systems()
        systems=[(n,[mp.mpf(1)/4],f,lambda t:[1/(1+3*mp.exp(-t))]) if n=="logistic" else (n,y,f,e) for n,y,f,e in systems]
        diff=lambda a,b:max(abs(x-y) for x,y in zip(a,b))
        for label,(A,b) in tables.items():
            N=W//len(b)
            for q in (24,53,113):
                a1=[[stored(x,q) for x in row] for row in A];b1=[stored(x,q) for x in b]
                z,ij,cost=repair(a1,b1)
                exact=prepare(a1,z,1024,False);hi=prepare(a1,b1,1024,False)
                lo=prepare(a1,b1,q,False)
                for s in systems:
                    p=next(r for r in prior["rows"] if r["method"]==label and r["q"]==q and r["model"]==s[0])
                    ref=solve_prepared(exact,s,T,N,1024)
                    high=solve_affine(hi,s,T,N,1024,*ij)
                    assert diff(ref,high)<mp.mpf("1e-280")
                    native=solve_affine(lo,s,T,N,q,*ij)
                    rows.append(dict(p,affine_arithmetic=mp.nstr(diff(ref,native),20),
                        affine_total=mp.nstr(diff(s[-1](T),native),20)))
            print(label,flush=True)
            dump_panel(HERE/"affine-output-p12.json.gz",dict(rows=rows))
if __name__=="__main__":main()
