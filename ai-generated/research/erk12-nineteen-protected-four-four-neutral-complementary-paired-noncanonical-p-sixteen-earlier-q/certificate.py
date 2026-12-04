"""Exact row minors and one-variable obstructions for the six site orders."""
from equations import *
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/
    "erk12-nineteen-protected-four-four-neutral-complementary-paired-noncanonical-final-q-complete"))
from both_raws import d4,resU,places,at
def degcheck(forms):
    assert all(f and f.degrees()[1]==0 for f in forms)
    degrees=[f.degrees()[0] for f in forms]
    for w,p in places():
        try:red=[at(f,w,p) for f in forms]
        except ValueError:continue
        if [f.degrees()[0] for f in red]==degrees and reduce(lambda a,b:a.gcd(b),red).total_degree()==0:return degrees,w,p
    raise ValueError(degrees)
def run(p,order):
    rows,pre=model(p,order)
    ks=['6H','6C','7C','2C','2H','3_','k_']
    def pure(k):
        assert not any(rows[k][:-1])
        return sat(rows[k][-1].n)
    def mi(s):
        return d4([rows[ks[int(i)]] for i in s])
    if order.endswith('I'):
        fs=[pure('6H'),pure('2C')]
    elif order=='HIR':fs=[pure('6H'),mi('1345')]
    elif order=='IHR':fs=[mi('1234'),mi('0125')]
    else:
        anchor,others=(('0123',['0136','0126','1346']) if order=='RIH' else ('1234',['0345','1345','1245']))
        f=mi(anchor);fs=[]
        for k in others:fs.append(sat(resU(f,mi(k))))
    ds,w,p0=degcheck(fs)
    print('PASS',''.join(map(str,p)),order,'univariate degrees',*ds,'unit gcd at',w,'mod',p0,flush=True)
if __name__=='__main__':
    for p in orbits()[int(sys.argv[1]) if len(sys.argv)>1 else 0:int(sys.argv[2]) if len(sys.argv)>2 else 15]:
        print('PRE',''.join(map(str,p)),'unprojected gcd unit; half-slope numerator nonzero; degrees',*model(p,None),flush=True)
        for o in permutations('RHI'):run(p,''.join(o))
