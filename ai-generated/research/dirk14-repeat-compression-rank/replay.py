"""Fixed outward determinant on actual compressed size-at-most-eleven forests."""
import sys
from pathlib import Path
from flint import arb as B, arb_mat

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"dirk14-weighted-repeat-compression"))
from replay import build, source

WORDS=[
    "AAACAA","ACAAACC","CACAACCCCC","","A","AC","ACCAACAACC","CCCACAAAAA",
    "AAACCCAACC","CCACAACCCC","CAA","CAAACAACAC","CAAA","ACC","CCCCAAAAAA",
    "AAAA","CACAAACC","CACAACCAC","AAAAA","AAAACACAAA",
]
assert len(set(WORDS))==20 and max(map(len,WORDS))==10

def evalword(A,c,word):
    v=[B(1)]*len(c)
    for op in word[::-1]:
        if op=="A":
            v=[source.dot(row,v) for row in A]
        else:
            assert op=="C"
            v=[a*b for a,b in zip(c,v)]
    return v

if __name__=="__main__":
    (A,_,x),_=build()
    c=[1-t for t in x]
    vectors=[evalword(A,c,w) for w in WORDS]
    det=arb_mat(vectors).det()
    assert 0 not in det
    print("20 actual rooted input words of grade at most 11, determinant",det.str(16))
