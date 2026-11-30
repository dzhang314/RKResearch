#!/usr/bin/env python3
"""One true grade-seven fit eliminates the last fixed seven-head chronology."""
from fractions import Fraction
from hashlib import sha256
from math import prod
from os import environ, pathsep
from pathlib import Path
from runpy import run_path

SOURCE="dirk14-m6-corefree-fixed-quintic-seven-head-chronology"
SOURCE_MANIFEST="15520f42c1544bf5f3ae37a505dac2c9730b4a167bada39c5f4d519872a99605"
HERE=Path(__file__).resolve().parent
roots=tuple(Path(r) for r in environ.get("RK_M5_INPUT_ROOTS",str(HERE.parent)).split(pathsep))
folder=next((r/SOURCE for r in roots if (r/SOURCE/"SHA256SUMS").is_file()
             and sha256((r/SOURCE/"SHA256SUMS").read_bytes()).hexdigest()==SOURCE_MANIFEST),None)
assert folder is not None
script=folder/"replay.py"
pinned=dict((p,h) for h,p in (line.split(maxsplit=1) for line in
                             (folder/"SHA256SUMS").read_text().splitlines()))
assert sha256(script.read_bytes()).hexdigest()==pinned["replay.py"]
lib=run_path(str(script))
Arithmetic,D,PLACES,models,red=(lib[k] for k in ("Arithmetic","D","PLACES","models","red"))
flint_ctx=lib["fmpz_mod_poly_ctx"]


def models7(A,roots,a):
    rs=tuple(x for x in roots if x!=a)
    P=A.hull(rs)
    T=[A.J(A.mul([0,1],P),r) for r in rs]
    guard,F,_,_,_,_,_=models(A,roots,a)
    assert all(guard)
    F=A.scale(A.div(1,F[4]),F) # monic cofactor quartic
    f0,f1,f2,f3,_=F
    sym=A.c(8*f1-4*f3*f2+f3**3)
    d=[f3,-2]
    u=[f2,-f3,1]
    n=A.add([f1],[0]+A.scale(-1,u))
    j=A.add(A.mul(u,d),A.scale(-1,n))
    sextic=A.add(A.mul(n,j),A.scale(-f0,A.mul(d,d)))
    assert len(sextic)==7 and sextic[-1]==1
    hats=[A.scale(A.div(1,r*(r-a)),A.mul([0,-a,1],A.lag(rs,r))) for r in rs]
    ca=[A.add(n,A.scale(r,[0]+d),A.scale(r*r,d)) for r in rs]
    cb=[A.add(j,A.scale(r,A.mul([f3,-1],d)),A.scale(r*r,d)) for r in rs]
    Tv=[A.div(t,A.ev(F,r)) for r,t in zip(rs,T)]
    R=[A.add(*(A.scale(t*h[k],b) for t,h,b in zip(Tv,hats,cb))) for k in range(7)]
    values=[]
    for r,t,Ap in zip(rs,T,ca):
        JR=A.add(*(A.scale(A.div(r**(k+1),k+1),R[k]) for k in range(7)))
        values.append(A.scale(A.div(1,t),A.mul(Ap,JR)))
    E=A.add(*(A.scale(A.lag(rs,r)[3],v) for r,v in zip(rs,values)))
    assert len(E)<=7
    return [sym],F,sextic,E


def det_bareiss(cols):
    n=len(cols)
    M=[[int(C[i]) if i<len(C) else 0 for C in cols] for i in range(n)]
    last,sign=1,1
    for i in range(n-1):
        j=next((j for j in range(i,n) if M[j][i]!=0),None)
        if j is None:
            return 0
        if i!=j:
            M[i],M[j]=M[j],M[i]
            sign=-sign
        p=M[i][i]
        for j in range(i+1,n):
            for k in range(i+1,n):
                q,r=divmod(p*M[j][k]-M[j][i]*M[i][k],last)
                assert r==0
                M[j][k]=q
            M[j][i]=0
        last=p
    return sign*M[-1][-1]


def main():
    for p in PLACES:
        A=Arithmetic(p)
        rs=tuple(r for r in range(p) if A.ev(D,r)==0)
        assert len(rs)==6 and 0 not in rs and 1 not in rs
        assert A.scale(429,A.hull(rs))==[c%p for c in D]
        fl=flint_ctx(p) if flint_ctx is not None else None
        ss,dd=[],[]
        for a in rs:
            data=models7(A,rs,a)
            rational=models7(Arithmetic(),rs,a)
            assert all(x==[red(y,p) for y in z] for x,z in zip(data,rational))
            [sym],F,H,E=data
            assert sym!=0
            assert A.gcd(H,E)==[1]
            cols=[A.rem([0]*j+E,H) for j in range(6)]
            det=det_bareiss(cols)%p
            assert det!=0 and A.rank(cols,6)==6
            if fl is not None:
                assert fl(H).gcd(fl(E)).degree()==0
            ss.append(sym)
            dd.append(det)
        print(f"{p}: six omitted roots; symmetric-factor guard product "
              f"{prod(ss)%p}, degree-six multiplication norm product {prod(dd)%p}")
    print("Fraction, modular gcd, integer Bareiss and independent column rank agree; "
          +("FLINT agrees." if flint_ctx is not None else "FLINT optional."))

if __name__=="__main__":
    main()
