#!/usr/bin/env python3
"""Exact finite fibres of the singular pure rear-star coefficient matrix."""
from rear_star_rankloss import *
from check_split_T_rear import check

def finalize(H,req,guard,src,tag):
    ff=H.factor()[1]
    print(tag,'factor degrees',[(r.degree(),e) for r,e in ff],flush=True)
    for f,e in ff:
        ans=check(f,req,src)
        if not ans:
            q=certificate(f,req,guard)
            if q[0] in proved:ans=q
        print(' rank branch',tag,'h-degree',f.degree(),'count',e,'h monic',f/f.leading_coefficient(),'check',ans,flush=True)
        assert ans is not None

if __name__=='__main__':
    so=Path(environ.get('RK_MP_LIB','/tmp/root-hh-flint-multipoint.so'))
    backend=fast_kernel(so) if so.exists() else None
    Delta,adj,E,gu,D,A0,A1,gh=prepare()
    extra=[(f'C{i}',(x+y*(d-(h-1))**2).n) for i,(x,y) in enumerate(adj)]
    assert all(v for _,v in extra)
    base=E+extra
    Hp=projection([D,A0,A1],gh,backend)
    assert Hp.degree()==8
    finalize(Hp,[D,A0,A1],gu,base,'rank A1=0')
    sq=-adj[0][0]/adj[0][1];A,B=toHU(sq.n),toHU(sq.d)
    guards=gu+[A1,A,B,A-B,A-2*B]
    g0=dict(E)
    (x,y),_=reduce_z(g0['G'],A,B);(X,Y),_=reduce_z(g0['01'],A,B)
    values=[strip(B*x*x-A*y*y,guards),strip(x*Y-y*X,guards)]
    assert all(D.gcd(w).is_constant() for w in values)
    # Only the two projections known to use a common real physical d are needed.
    Hb=projection([D,*values],[g for g in guards if not deg(g)[1]],backend,limit=64)
    assert Hb.degree()==64
    finalize(Hb,[D,*values],guards,base,'rank A1!=0')
