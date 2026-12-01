from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'dirk14-seven-old-separated-zero-pair-second-radius'))
from contact_box import polynomials,atlas
from algebra import pivots,rank
from span import check
from higher import certify

if __name__=="__main__":
    check()
    P=polynomials()
    pivots(P)
    rank(P)
    L,R,_=atlas(P)
    certify(L,R,P)
