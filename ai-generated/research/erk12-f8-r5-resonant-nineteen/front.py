"""Exact literal F8 and prime source spans."""
from fractions import Fraction as Q
from pathlib import Path
from importlib.util import spec_from_file_location,module_from_spec
P=Path(__file__).resolve().parents[1]/'erk12-twenty-rough-five-signed-mixed-lock'/'verify.py'
sp=spec_from_file_location('F8previous',P);V=module_from_spec(sp);sp.loader.exec_module(V)
def profile(y):
    A=[list(map(Q,b.split())) for b in ('','1/4','1/8 1/8','0 -1/2 1',
                            '3/16 0 0 9/16','-3/7 2/7 12/7 -12/7 8/7')]
    b=[Q(a,90)for a in (7,0,32,12,32,7)]
    c=list(map(sum,A));A.append(b)
    reads=[V.ek(0,7),V.ek(6,7),b+[Q(0)],[a*t for a,t in zip(b,c)]+[Q(0)]]
    m=lambda n:[[Q(j==0),Q(1),Q(1,j+1),Q(1,j+2)]for j in range(n)]
    D3=V.solve(list(map(list,zip(*m(4)))),reads)
    A.append([V.at(V.prim(f),Q(1,2))for f in zip(*D3)])
    D4=V.solve(list(map(list,zip(*[r+[Q(1,2)**j]for j,r in enumerate(m(5))]))),
               [r+[Q(0)]for r in reads]+[V.ek(7,8)])
    f=V.phi(A)
    def rho(t):
        m=V.size(t); d=V.mat(D4,f(t))+[Q(0)]*(8-5)
        return [Q(j==m-1)*Q(m,V.fac(t))-q for j,q in enumerate(d)]
    W=[];levels=V.levels[:]
    while len(levels)<8:levels.append(sorted({r for t in levels[-1]for r in V.graft(t)}))
    assert all(not any(rho(t))for S in levels[:4]for t in S)
    for n in range(5,9):
        fs=[rho(t)for t in levels[n-1]if all(V.size(k)<=4 for k in t)]
        assert all(not V.at(f,x)for f in fs for x in [Q(0),Q(1,2),Q(1)])
        W+=fs
        print('prime F8',n,len(fs),'rank',V.rkrows(fs),'union',V.rkrows(W))
    from itertools import zip_longest
    for t in V.levels[4]:
        h=rho(t)
        v=[a-b for a,b in zip(rho((t,)),V.prim(h)[:8],strict=True)]
        assert not any(v[6:])
        assert all(not V.at(v,x)for x in [Q(0),Q(1,2),Q(1)])
    print('Nine actual adjacent forward source differences lie in the true degree-five paid space.')
    return A,D4,rho
if __name__=='__main__':profile(None)
