#!/usr/bin/env python3
"""Actual exact non-origin algebraic tableau from a root of the compact cubic."""
from fractions import Fraction as F
from pathlib import Path
import sys,json
sys.path.insert(0,str(Path(__file__).resolve().parent.parent / "erk10-fifteen-nonorigin-cubic"))
from compact import tail,matrix,sumprod,compact,head,nonlinear,eq_poly,literal,val,require
from tower import Ext
def exact_outer(c,g,R):
    D,Del,Ns,Np,C,_=compact(c,g,R,verify=True)
    require(C and C.degree()==3,"direction cubic not cubic")
    poly=list(reversed(eq_poly(C).monic().all_coeffs()))
    K=Ext(F,[F(u)for u in poly],"tau")
    t=K.variable()
    assert val(list(map(F,poly)),t)==0
    rows=matrix(D,t)
    s,p=sumprod(rows)
    print("exact compact cubic and its two head rows passed",flush=True)
    De=Ext(K,[t,D["omega"]*t-c,1],"d")
    d=De.variable();e=c-D["omega"]*t-d
    He=Ext(De,[p,-s,1],"a")
    a=He.variable();b=s-a
    sts=head(c,d,g,R,a,b,(e,D["f"],D["h"],D["M"],D["JM"]),origin=False)
    print("actual head cardinals, all four head ratios and stage-f transition passed",flush=True)
    z=nonlinear(sts)
    A,w,x=literal.full(sts,z)
    print("exact nonlinear moments, eight physical raw words, old decoder and strict Fin15 passed",flush=True)
    assert len(w)==len(A)==15 and all(len(r)==15 for r in A)
    assert all(not u for i,row in enumerate(A)for u in row[i:])
    bush=11*sum(u*v**10 for u,v in zip(w,x))-1
    assert bush and bush*bush.inverse()==1
    print("order-eleven bush is a unit in the cubic-quadratic-quadratic algebra",flush=True)
    def ser(K,z):
        if K is F:return str(F(z))
        z=K(z)
        return [ser(K.base,z.x[i] if i<len(z.x) else 0)for i in range(K.degree)]
    D=dict(schema="ascending tower coordinates; R/g/a keys correspond to tau/d/a",
           generators=["tau","d","a"],outer=list(map(str,(c,g,R,D["f"],D["h"]))),
           relations={l:[ser(k.base,u)for u in k.rel]for l,k in zip(("R","g","a"),(K,De,He))},
           A=[[ser(He,z)for z in r]for r in A],b=[ser(He,z)for z in w],clocks=[ser(He,z)for z in x],
           normalized_order11_bush_defect=ser(He,bush))
    Path(sys.argv[2]).write_text(json.dumps(D,separators=(",",":"))+"\n")
if __name__=="__main__":
    exact_outer(*map(F,sys.argv[3:] or ["1/2","2/3","1/4"]))
