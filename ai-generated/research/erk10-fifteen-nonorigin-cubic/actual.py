#!/usr/bin/env python3
"""Exact rational followup to the finite projective anchor sieve."""
from fractions import Fraction as F
from pathlib import Path
from collections import Counter
from math import gcd
import sys,json
sys.path.insert(0,str(Path(__file__).parent))
from compact import (compact,eq_poly,tail,matrix,sumprod,two,sqrtq,head,nonlinear,literal,Reject,require)
from spectrum import late,val
def candidate(D,tau,C):
    c,g,R=D["c"],D["g"],D["R"]
    require(tau,"inner_product_zero")
    S0,P0=sumprod(matrix(D,tau))
    require(P0,"head_product_zero")
    ab=two(S0,P0,"head_discriminant")
    de=two(c-D["omega"]*tau,tau,"inner_discriminant")
    for a,b in ab:
      for d,e in de:
        C["both_split"]+=1
        try:
            V=late(c,d,g,R)
            assert V[:3]==(e,D["f"],D["h"])
            s=head(c,d,g,R,a,b,V,origin=D["origin"])
            z=nonlinear(s)
            A,w,x=literal.full(s,z)
        except Reject as e: C["literal_"+str(e)]+=1;continue
        err,n=literal.rooted(A,x,w,10)
        assert err is None and sum(n.values())==1205
        defr=sum(u*t**10 for u,t in zip(w,x))*11-1
        assert defr
        pos=dict(A=A,b=w,c=x,defect=defr,clocks=[c,g,R,a,b,d,e],origin=D["origin"],tau=tau)
        Path(sys.argv[3]).write_text(json.dumps(pos,default=str,separators=(",",":"))+"\n")
        print("EXACT RATIONAL literal exact order ten origin",D["origin"],"c,g,R,a,b,d,e=",pos["clocks"],"bush",defr,flush=True)
        raise SystemExit
def run():
    vals=[tuple(map(F,v.split()))for v in Path(sys.argv[2]).read_text().splitlines()]
    counter=Counter();os=[]
    for c,g,R in vals:
        try:
          D=tail(c,g,R)
          if D["origin"]:
            print("rational origin outer spectrum",c,g,R,D["h"],D["f"],flush=True)
            os.append(D)
            counter["origin"]+=1
            continue
          d,Del,S,P,C,Q=compact(c,g,R)
          roots=eq_poly(C).ground_roots()
          if not C:
              counter["cubic_identically_zero"]+=1
              print("identically zero cubic",c,g,R,D["h"],D["f"],flush=True)
              continue
          counter["rational_tau_count"]+=len(roots)
          if roots:
              print("non-origin rational tau",c,g,R,D["h"],D["f"],list(roots),flush=True)
          for t in roots:
            try:candidate(D,F(t),counter)
            except Reject as e:counter["tau_"+str(e)]+=1
        except Reject as e:counter["outer_"+str(e)]+=1
    print("exact non-origin followthrough",dict(counter),flush=True)
    Path(sys.argv[3]+".origin").write_text("\n".join(f"{D['c']} {D['g']} {D['R']}"for D in os)+"\n")
if __name__=="__main__":run()
