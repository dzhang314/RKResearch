#!/usr/bin/env python3
"""Fixed linear/cubic cofactor fits and the affine ratio for the coprime branch."""
from hashlib import sha256
from math import prod
from os import environ,pathsep
from pathlib import Path
from runpy import run_path

HERE=Path(__file__).resolve().parent
source="dirk14-m6-corefree-fixed-quintic-seven-head-chronology"
digest="15520f42c1544bf5f3ae37a505dac2c9730b4a167bada39c5f4d519872a99605"
roots=tuple(Path(p) for p in environ.get("RK_M5_INPUT_ROOTS",str(HERE.parent)).split(pathsep))
folder=next((r/source for r in roots if (r/source/"SHA256SUMS").is_file()
             and sha256((r/source/"SHA256SUMS").read_bytes()).hexdigest()==digest),None)
assert folder is not None
pinned={p:h for h,p in (s.split(maxsplit=1) for s in (folder/"SHA256SUMS").read_text().splitlines())}
assert sha256((folder/"replay.py").read_bytes()).hexdigest()==pinned["replay.py"]
lib=run_path(str(folder/"replay.py"))
Arithmetic,D,PLACES,models,red=(lib[k] for k in ("Arithmetic","D","PLACES","models","red"))
flint_ctx=lib["fmpz_mod_poly_ctx"]


def gate(A,roots,a):
    rs=tuple(x for x in roots if x!=a)
    P=A.hull(rs)
    T=[A.J(A.mul([0,1],P),r) for r in rs]
    guards,F0,_,_,_,_,hp=models(A,roots,a)
    assert all(guards)
    F=A.scale(A.div(1,F0[4]),F0)
    hats=[A.scale(A.div(1,r*(r-a)),A.mul([0,-a,1],A.lag(rs,r))) for r in rs]
    tv=[A.div(t,A.ev(F,r)) for r,t in zip(rs,T)]
    linear=[[r,-1] for r in rs]
    cubic=[[A.ev(F[j+1:],r) for j in range(4)] for r in rs]
    out=[]
    for B,Astar,k in [(linear,cubic,4),(cubic,linear,2)]:
        R=[A.add(*(A.scale(h[i]*t,b) for h,t,b in zip(hats,tv,B))) for i in range(7)]
        vals=[]
        for r,t,ap in zip(rs,T,Astar):
            JR=A.add(*(A.scale(A.div(r**(i+1),i+1),R[i]) for i in range(7)))
            vals.append(A.scale(A.div(1,t),A.mul(ap,JR)))
        out.append(A.add(*(A.scale(A.lag(rs,r)[k],v) for r,v in zip(rs,vals))))
    rho=A.c(A.div(hp[3],hp[4])-P[4])
    r9=A.rem(A.mul([-rho,1],hp),P)
    assert len(r9)<=4                   # full exact degree-four cancellation, not truncation
    return F,out[0],out[1],r9


def main():
    for p in PLACES:
        A=Arithmetic(p)
        roots=tuple(r for r in range(p) if A.ev(D,r)==0)
        assert len(roots)==6 and 0 not in roots and 1 not in roots
        assert A.scale(429,A.hull(roots))==[c%p for c in D]
        rows=[]
        fl=flint_ctx(p) if flint_ctx is not None else None
        for a in roots:
            data=gate(A,roots,a)
            rational=gate(Arithmetic(),roots,a)
            assert all(x==A.trim([red(y,p) for y in z]) if k==3
                       else x==[red(y,p) for y in z] for k,(x,z) in enumerate(zip(data,rational)))
            F,e6,e8,r9=data
            assert len(r9)==4 and r9[3]!=0
            for h in (e6,e8):
                cols=[A.rem([0]*i+h,F) for i in range(4)]
                assert A.rank(cols,4)==4
                assert A.gcd(F,h)==[1]
                if fl is not None:
                    assert fl(F).gcd(fl(h)).degree()==0
            rows.append(r9[3])
        print(f"{p}: six degree-six-prefix cubic/linear fit obstructions; "
              f"uniquely centered high ratio degree-three product {prod(rows)%p}")
    print("Fraction, modular Euclid and quotient-column rank agree; "
          +("FLINT agrees." if flint_ctx is not None else "FLINT optional."))

if __name__=="__main__":
    main()
