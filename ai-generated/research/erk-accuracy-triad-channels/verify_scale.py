#!/usr/bin/env python3
"""Exact all-phase cancellation and sharp coefficient-only scaling control."""
from fractions import Fraction as Q
import gmpy2 as G,json
def main():
    signs={'positive':0,'negative':0};checks=0
    for q in range(2,257):
        u=Q(1,2**q);sig=(-1)**q;lam=1+sig*u/2
        with G.context(precision=q,round=G.RoundToNearest):
            F=G.mpfr
            b1=F(G.mpq(1,3));b2=F(G.mpq(2,3))
            assert Q(str(G.mpq(b1)))==lam/3 and Q(str(G.mpq(b2)))==2*lam/3
            x=F(1);h=F(G.mpq(1,2));s=F(0)
            for b in (b1,b2):s=s+b*x
            assert s==1
            out=x+h*s
            assert Q(str(G.mpq(out)))==Q(3,2)
        intended=Q(3,2);stored=1+lam/2;native=Q(3,2)
        ea=native-stored;ec=stored-intended
        assert ea==-sig*u/4 and ec==sig*u/4 and ea+ec==0 and ea!=0
        # Second-step coefficient-only prediction with exact previous ec.
        true=(1+lam/2)*stored-Q(9,4)
        pred=Q(3,2)*ec+(lam-1)*native/2
        assert true==3*sig*u/4+u*u/16 and pred-true==-u*u/16
        signs['positive'if sig>0 else'negative']+=1;checks+=1
    print(json.dumps(dict(precisions=checks,full_exact_cancellation=checks,coefficient_only_sharp_scaling=checks,
                          phase_counts=signs),sort_keys=True))
if __name__=='__main__':main()
