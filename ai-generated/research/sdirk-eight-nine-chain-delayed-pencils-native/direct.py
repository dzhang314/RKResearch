"""Independent integer full-chain controls; the two heads are built from actual row sums and unnormalized b."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from random import Random
R=Path(__file__).resolve().parent
b=SourceFileLoader('literalPhysicalPencil',str(R.parent/'sdirk-eight-offcentre-physical-rank-pencils-native/direct.py')).load_module()
def main():
    rng=Random(9190204);counts=[0]*4;silent=0;equal=0
    for j in range(360):
        n,c,r,w,p,l,x,y,P,Q=b.fixture(None,j,rng);nn=b.tr(n)
        h=b.dot(y,b.mul(n,b.mul(n,b.mul(n,x))))
        assert h==y[6]*n[6][5]*n[5][4]*n[4][3]*x[3]
        assert (h==0)==(x[3]==0 or y[6]==0)
        f,s=x[3]==0,y[6]==0;counts[int(f)+2*int(s)]+=1
        if f:b.restrict(Q,b.after(n,c,x),l,5,6)
        if s:b.restrict(b.after(nn,r,y),P,l,3,4)
        silent+=any(e==0 for e in w);equal+=c[4]==c[5]
    assert min(counts)>0
    print('360 original nine-edge chain controls, counts for no loss, only ordinary, only signed, both:',counts)
    print('silent-weight fixtures',silent,'repeated middle clocks',equal,'; exact three-hop product and delayed two-site pencils passed.')
    print('Local algebra/graph checks; full order-eight equations are not asserted for these fixtures.')
if __name__=='__main__':main()
